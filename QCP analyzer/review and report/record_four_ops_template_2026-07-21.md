# Record 层与有理分式四则运算模板交接记录

日期：2026-07-21

本文记录 `ellipse.c` Record 化实验中得到的经验，目的是让后续继续处理 `ellipse / hyperbola / parabola / conic_raw` 时，不再反复陷入底层资源展开、`symexec` 前置条件匹配失败、assert 过长等问题。

## 1. Record 层的目的

原来的写法中，一个几何对象会在 annotation 里展开成大量底层参数，例如：

- 分子数组
- 分母数组
- 分子次数
- 分母次数
- workspace 中每个临时变量的资源
- 每一步运算后的中间表达式

这会导致两个问题：

- C 文件里的 `Require / Assert / Ensure` 极长，一处修改会牵动大量重复内容。
- `symexec` 匹配函数调用前置条件时，经常需要从几何 predicate 展到底层 `rat_poly_store_Z`，造成调试困难和运行缓慢。

Record 层的作用是把“数学值”先封装起来：

- `rat_frac_val` 表示一个有理分式值。
- `rat_point_val` 表示一个点。
- `rat_ellipse_val` 表示一个椭圆构造参数。

这样 annotation 里只传递 `ev`、`tv`、`onev`、`twov` 这类 Record ghost value，而不是到处传十几个 list。

注意：Record 层不改变 C 的 struct 布局，也不替代已有内存 predicate。它只是给 annotation 和 proof_manual 提供一个更高层的数学命名层。

## 2. `ev / onev / tv / twov` 在哪里定义

它们不是 C 变量，而是 QCP annotation 的 ghost variable。

在当前 Record scratch 中，位置是：

`D:\QualifiedCProgramming-main\QualifiedCProgramming-main\.tmp\rat_geo_record_candidate\ellipse_record_param_missed.c`

函数合同里有：

```c
/*@ With (ev : rat_ellipse_val) (tv onev twov : rat_frac_val) (n m : Z)
```

含义如下：

- `ev : rat_ellipse_val`：抽象椭圆参数，对应 C 指针 `struct rat_ellipse *e`。
- `tv : rat_frac_val`：抽象参数 `t`，对应 C 指针 `struct rat_poly *t`。
- `onev : rat_frac_val`：抽象常量 `one`，对应 C 指针 `struct rat_poly *one`。
- `twov : rat_frac_val`：抽象常量 `two`，对应 C 指针 `struct rat_poly *two`。

Record 类型定义在：

`D:\QualifiedCProgramming-main\QualifiedCProgramming-main\.tmp\rat_geo_record_candidate\rat_geo_record_lib.v`

核心定义：

```coq
Record rat_frac_val := mk_rat_frac_val {
  rfv_num : list Z;
  rfv_den : list Z;
}.
```

因此：

- `rfv_num(onev)` 是 `one` 的分子多项式系数列表。
- `rfv_den(onev)` 是 `one` 的分母多项式系数列表。
- `rfv_num(tv)` 是 `t` 的分子。
- `rfv_den(tv)` 是 `t` 的分母。

椭圆 Record 中的字段通过 projection 访问，例如：

- `rev_center_x(ev)`
- `rev_center_y(ev)`
- `rev_real_scale(ev)`
- `rev_imag_scale(ev)`
- `rev_dir_x(ev)`
- `rev_dir_y(ev)`

所以：

- `rfv_num(rev_center_x(ev))` 是椭圆中心 x 坐标的分子。
- `rfv_den(rev_center_x(ev))` 是椭圆中心 x 坐标的分母。
- `rfv_num(rev_real_scale(ev))` 是实轴尺度的分子。

这些投影函数来自 Rocq 的 `Record` 自动生成，不是 C 函数。

## 3. 四则运算的统一写法

后续大量几何构造都会调用：

- `rat_poly_add_general`
- `rat_poly_sub_general`
- `rat_poly_mul_general`
- `rat_poly_div_general`
- `rat_poly_square_general`

每个调用都应该按“三段式”写。

### 3.1 调用前：显式给出 call-ready 与 frame

不要指望 `symexec` 自动从几何 predicate 中推出 `rat_poly_*_general_call_ready_Z`。

调用前应显式写：

```c
/*@ Assert
  rat_poly_OP_general_call_ready_Z(
    a_num, a_den,
    b_num, b_den,
    an, am, bn, bm
  ) &&
  stage_before_frame_Z(...)
*/
```

这里 `OP` 替换为：

- `add`
- `sub`
- `mul`
- `div`

`stage_before_frame_Z` 里必须包含下一次调用真正需要的资源：

```coq
rat_poly_store_value_exists_Z(a, an, am, a_num, a_den)
rat_poly_store_value_exists_Z(b, bn, bm, b_num, b_den)
rat_poly_undef_exists_Z(out, out_num_deg, out_den_deg)
workspace_undef_for_this_operation(ws_op, ...)
```

### 3.2 调用：只调高层 general 接口

调用点只应该调用 `rat_poly_*_general`，不要在高层几何文件里碰底层 `poly_frac_*`。

```c
rat_poly_mul_general(&(ws->op_mul), &(ws->real_alpha), &(ws->alpha), &(e->real_scale));
```

调用点不要写底层数组 copy、padding、乘法细节。那些应该封装在 `rat_poly_extra.c` / `rat_poly_extra_general` 一类接口里。

### 3.3 调用后：用 staged frame 重新打包

调用返回后，`symexec` 通常知道的是通用表达式，例如：

```coq
rat_poly_mul_general_num_Z(a_num, a_den, b_num, b_den)
rat_poly_mul_general_den_Z(a_den, b_den)
```

但几何后续阶段往往希望使用语义名字，例如：

```coq
ellipse_real_alpha_num_Z(...)
ellipse_real_alpha_den_Z(...)
```

不要在每个 assert 里展开证明它们相等。更好的方式是定义一个 staged frame：

```coq
rat_ellipse_param_after_realimag_frame_val_Z(...)
```

这个 frame 负责把刚产生的结果重新打包成语义名字：

```coq
rat_poly_store_value_exists_Z(
  &(ws->real_alpha),
  ellipse_real_alpha_num_deg_Z ...,
  ellipse_real_alpha_den_deg_Z ...,
  ellipse_real_alpha_num_Z ...,
  ellipse_real_alpha_den_Z ...
)
```

然后在 C 中只写：

```c
/*@ Assert
  next_call_ready_facts &&
  rat_ellipse_param_after_realimag_frame_val_Z(...)
*/
```

这比重复写几十行底层资源稳定得多。

## 4. 输出次数必须用通用函数形式

函数调用前，`out` 的次数最好写成通用接口的形式，而不是几何 helper alias。

例如乘法前：

```coq
rat_poly_mul_general_num_deg_Z(an, am, bn, bm)
rat_poly_mul_general_den_deg_Z(an, am, bn, bm)
```

不要直接写：

```coq
ellipse_real_alpha_num_deg_Z(...)
ellipse_real_alpha_den_deg_Z(...)
```

原因：即使两者在 Rocq 中可化简为同一个结果，`symexec` 在函数前置条件匹配时经常是偏 syntactic 的，不能稳定完成这个转换。

建议：

- 调用前使用 `rat_poly_*_general_*_deg_Z`。
- 调用后再通过 staged frame 改名为 `ellipse_*_deg_Z`。

## 5. workspace 选择规则

`add/sub` 和 `mul/div` 对 workspace 的需求不同。

### add/sub

`add/sub` 需要临时 workspace，一般使用：

```coq
rat_poly_binary_workspace_tmp_undef_exists_Z(...)
```

因为加减法需要交叉相乘后再加减，中间有 tmp 数组。

### mul/div/square

`mul/div/square` 通常使用：

```coq
rat_poly_binary_workspace_core_undef_exists_Z(...)
```

因为它们主要是 numerator/denominator 的乘法组合，不需要 add/sub 的额外 tmp frame。

如果 `symexec` 在某个调用点报：

```text
Cannot derive the precondition of function rat_poly_mul_general
```

优先检查三件事：

1. 输入 `a/b` 是否是 `rat_poly_store_value_exists_Z`。
2. 输出 `out` 是否是 `rat_poly_undef_exists_Z`，且次数写成通用 `rat_poly_mul_general_*_deg_Z`。
3. workspace 是否是 `rat_poly_binary_workspace_core_undef_exists_Z`。

## 6. strategy 规则的经验

如果 staged frame 是 `Assertion` wrapper，那么需要给 strategies 加左展开规则。

推荐只加 left rule：

```text
id : 900xx
priority : ...
left : rat_ellipse_param_after_X_frame_val_Z(...) at 0
action :
  left_erase(0);
  left_add(...);
  ...
```

目前经验：

- left unfold rule 足够支持 precondition 推进。
- 不要随便加 right rule。
- 之前给某个 frame 加 right rule 后，`symexec` 曾直接崩溃，退出码为 `-1073741819`。

所以后续规则优先策略是：

1. 先加 left rule。
2. 若目标右侧真的需要构造该 frame，再考虑 right rule。
3. 不要为了“对称完整”主动加 right rule。

## 7. 不要把 call-ready 藏太深

如果写：

```coq
rat_ellipse_param_after_t2_ready_val_Z(...)
```

然后希望 `symexec` 自动推出：

```coq
rat_poly_add_general_call_ready_Z(...)
rat_poly_sub_general_call_ready_Z(...)
```

这个通常不稳定。

更稳的写法是在 C `Assert` 中直接放 raw call-ready：

```c
/*@ Assert
  rat_poly_sub_general_call_ready_Z(...) &&
  rat_poly_add_general_call_ready_Z(...) &&
  rat_ellipse_param_after_t2_frame_val_Z(...)
*/
```

总结：

- frame 可以封装。
- call-ready 尽量显式。
- 语义 helper 可以在 frame 内部承接，但函数前置条件匹配所需的纯事实不要藏得太深。

## 8. 推荐的阶段划分

对于椭圆参数化：

```text
t2
  -> one_minus_t2 / one_plus_t2 / two_t
  -> alpha / beta
  -> real_alpha / imag_beta
  -> real_x / imag_x
  -> x_shift
  -> out.x
  -> real_y / imag_y
  -> y_shift
  -> out.y
```

每一阶段都应该有一个 staged frame：

```coq
rat_ellipse_param_after_t2_frame_val_Z
rat_ellipse_param_after_addsub_frame_val_Z
rat_ellipse_param_after_div_frame_val_Z
rat_ellipse_param_after_realimag_frame_val_Z
rat_ellipse_param_after_xmul_frame_val_Z
rat_ellipse_param_after_xshift_frame_val_Z
rat_ellipse_param_after_outx_frame_val_Z
...
```

不要试图用一个巨大 frame 覆盖全部流程。巨大 frame 会导致：

- strategy 展开一次产生太多资源。
- `Assert` 极长。
- debug 时无法判断哪一个资源匹配失败。

也不要每一步完全裸写底层资源。裸写会导致：

- C 文件失控增长。
- 修改一个中间表达式会影响几十处。

当前推荐粒度是：每 1 到 2 个四则运算一段。

## 9. 对 conic_raw 的预判

`conic_raw` 阶段会比 `param_point` 更容易重复出问题，因为它包含更多二次型系数组合：

```text
A, B, C, D, E, F
```

每个系数都可能由多次 `mul/add/sub/div` 组成。

如果仍按旧写法，很容易回到 300 行 assert 的状态。

建议先按以下方式组织：

1. 为每个系数建立 staged frame：
   - `after_raw_A_frame`
   - `after_raw_B_frame`
   - ...
   - `after_raw_F_frame`

2. 每个 staged frame 只暴露下一步需要的资源，不要一次暴露所有历史中间量。

3. 每次调用前显式写 raw call-ready。

4. 每次调用后用 frame 把通用 `rat_poly_*_general_*_Z` 结果改名为几何语义 helper。

5. 如果某个几何 helper 与通用结果 defeq，但 `symexec` 不认，就不要继续硬猜，直接增加一个 stage frame 或者把调用前输出次数改成通用形式。

## 10. 后续助手的执行顺序建议

如果继续处理 `ellipse.c`，建议顺序如下：

1. 不要先追求最短 annotation。
2. 先用 staged frame 跑通 `param_point_impl`。
3. 每跑通一段，记录对应 frame 和 strategy。
4. 等完整跑通后，再压缩明显重复的 frame。
5. 不要反复修改 `rat_poly_extra` 的已验证接口，除非确认接口语义本身缺失。
6. 如果 `symexec` 卡在某个 `rat_poly_*_general` 调用，优先检查调用前四件事：
   - call-ready 是否显式存在。
   - 输入 store 是否是 value_exists。
   - 输出 undef 次数是否是通用 deg 函数。
   - workspace predicate 是否匹配该运算类型。

## 11. 一句话原则

四则运算调用点不要碰底层，但也不要把函数前置条件藏进过深的几何封装里。

最稳定的模式是：

```text
显式 call-ready
+ 小粒度 staged frame
+ 通用 deg 形式匹配函数前置条件
+ 调用后再打包成几何语义名字
```

