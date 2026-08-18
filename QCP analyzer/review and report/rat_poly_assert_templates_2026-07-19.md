# rat\_poly 四则运算断言固定写法模板

本文档先给出一套可执行的固定写法，用于 `rat_poly_*_general` 连续证明场景。目标不是一次写到最完美，而是先形成统一套路，后续在 `ellipse.c` 等文件里边用边修。

## 1. 总原则

对连续四则运算，不在函数体里长期维护大段手写展开 `Assert`。

固定分成四层：

1. 数学别名层
2. 局部资源谓词层
3. strategy 展开层
4. 函数体短断言层

函数体里只保留：

- 若干 C 调用
- 一条短 `Assert 某个 *_resources_Z`

不要在函数体里重复展开 20~100 行 proof state。

---

## 2. 固定分层

### 2.1 数学别名层

每个中间量先定义四个对象：

- `xxx_num_deg_Z`
- `xxx_den_deg_Z`
- `xxx_num_Z`
- `xxx_den_Z`

作用：

- 固定“这个中间量到底是什么”
- 让函数体和策略里不再反复写长公式
- 让后续 `ready/resources` 可以直接复用

典型例子：

- `ellipse_center_dot_num_deg_Z`
- `ellipse_center_dot_den_deg_Z`
- `ellipse_center_dot_num_Z`
- `ellipse_center_dot_den_Z`

如果某个中间量只是另一个基础运算的次数别名，也仍然建议显式定义。

---

### 2.2 局部资源谓词层

对每一小段连续运算，定义一个局部谓词：

- `xxx_ready_Z`：只放纯逻辑可调用条件
- `xxx_resources_Z`：只放分离逻辑资源
- `xxx_ready_resources_Z`：当这两者总是一起使用时，直接合并

推荐优先用 `xxx_ready_resources_Z`，因为函数体里最省。

一个局部块的范围建议只覆盖：

- 1 个平方
- 或 1 个取负
- 或 2 个乘法后接 1 个加法
- 或 2 个乘法后接 1 个减法

不要一口气跨 6~10 条语句。

---

### 2.3 strategy 展开层

每个局部谓词都在 `rat_geo.strategies` 里配一对规则：

- `left : ...`
- `right : ...`

作用：

- 让验证器在需要时自动展开
- 避免函数体手写长断言后状态丢失

建议格式固定：

```text
id : N
priority : core(4)
left : some_predicate(...) at 0
action : left_erase(0);
         left_add(...);
         left_add(...);

id : N+1
priority : core(4)
right : some_predicate(...) at 0
action : right_erase(0);
         right_add(...);
         right_add(...);
```

---

### 2.4 函数体短断言层

函数体中只保留这种风格：

```c
rat_poly_mul_general(...);
rat_poly_mul_general(...);
/*@ Assert some_ready_resources_Z(...) */
rat_poly_add_general(...);
```

不要在函数体里长期保留大段：

- `rat_poly_*_call_ready_Z(...)`
- `rat_poly_*_undef_exists_Z(...)`
- `rat_poly_store_value_exists_Z(...)`

这些内容应该被吸收到局部谓词里。

---

## 3. 推荐模板

## 3.1 单步乘法模板

适用：

- `rat_poly_mul_general(ws, out, a, b);`

固定骨架：

### 数学别名

- `mul_num_deg_Z`
- `mul_den_deg_Z`
- `mul_num_Z`
- `mul_den_Z`

### 局部谓词

如果只给这一句服务，一般不单独建谓词，除非这句乘法结果会被后面多个块复用。

### 函数体写法

```c
/*@ Assert
      rat_poly_mul_general_call_ready_Z(...) &&
      rat_poly_binary_workspace_core_undef_exists_Z(...) *
      rat_poly_undef_exists_Z(...) *
      rat_poly_store_value_exists_Z(a, ...) *
      rat_poly_store_value_exists_Z(b, ...)
*/
rat_poly_mul_general(...);
```

备注：

- 这是唯一允许临时保留手写 `Assert` 的基础模板
- 但如果同类乘法反复出现，后面应抽成块级谓词

---

## 3.2 双乘法后加法模板

适用：

```c
rat_poly_mul_general(... out1 ...);
rat_poly_mul_general(... out2 ...);
rat_poly_add_general(... out3, out1, out2);
```

这是当前最重要的模板。

### 数学别名层

定义：

- `term1_*`
- `term2_*`
- `sum_*`

其中：

- `term1` / `term2` 是两个乘法结果
- `sum` 是加法结果

### 局部谓词层

固定定义一个：

- `xxx_ready_resources_Z`

内容包含：

1. `rat_poly_add_general_call_ready_Z(...)`
2. `rat_poly_binary_workspace_tmp_undef_exists_Z(op_add_...)`
3. `rat_poly_undef_exists_Z(out_sum, sum_num_deg, sum_den_deg)`
4. `rat_poly_store_value_exists_Z(out1, term1_num_deg, term1_den_deg, ...)`
5. `rat_poly_store_value_exists_Z(out2, term2_num_deg, term2_den_deg, ...)`

### strategy 展开层

给 `xxx_ready_resources_Z` 写 left/right 两条规则。

### 函数体层

```c
rat_poly_mul_general(... out1 ...);
rat_poly_mul_general(... out2 ...);
/*@ Assert xxx_ready_resources_Z(...) */
rat_poly_add_general(... out_sum, out1, out2);
```

### 当前项目中的样板候选

- `center_dot_x + center_dot_y -> center_dot`
- `raw_a1 + raw_a2 -> raw.A`
- `raw_f_left1 + raw_f_left2 -> raw_f_left`

---

## 3.3 双乘法后减法模板

适用：

```c
rat_poly_mul_general(... out1 ...);
rat_poly_mul_general(... out2 ...);
rat_poly_sub_general(... out3, out1, out2);
```

与加法模板完全同构，只需把：

- `add_general`

替换为：

- `sub_general`

固定包含：

1. `rat_poly_sub_general_call_ready_Z(...)`
2. `rat_poly_binary_workspace_tmp_undef_exists_Z(op_sub_...)`
3. `rat_poly_undef_exists_Z(out_sub, sub_num_deg, sub_den_deg)`
4. 两个输入中间量的 `store_value_exists_Z`

### 当前项目中的样板候选

- `center_cross_x - center_cross_y -> center_cross`
- `imag2 - real2 -> raw_b_base`

---

## 3.4 值后取负模板

适用：

```c
rat_poly_neg(out, a);
```

推荐单独抽成一个小块：

- `xxx_neg_ready_resources_Z`

内容包含：

1. `rat_poly_neg_call_ready_Z(...)`
2. `rat_poly_undef_exists_Z(out, ...)`
3. `rat_poly_store_value_exists_Z(a, ...)`

### 当前项目中的样板候选

- `center_dot -> neg_center_dot`

---

## 3.5 值后平方模板

适用：

```c
rat_poly_square_general(... out2, out1);
```

固定块：

- `xxx_square_ready_resources_Z`

内容包含：

1. `rat_poly_square_general_call_ready_Z(...)`
2. `rat_poly_binary_workspace_core_undef_exists_Z(op_square_...)`
3. `rat_poly_undef_exists_Z(out_square, ...)`
4. `rat_poly_store_value_exists_Z(in_value, ...)`

### 当前项目中的样板候选

- `dir_norm -> dir_norm2`
- `neg_center_dot -> neg_center_dot2`
- `center_cross -> center_cross2`

---

## 4. 模板命名建议

建议命名稳定统一：

- `foo_ready_Z`
- `foo_resources_Z`
- `foo_ready_resources_Z`
- `foo_square_resources_Z`

不要混用太多风格。

推荐：

- 若函数体里要直接 `Assert`，优先用 `*_ready_resources_Z`
- 若后面还要被更大块复用，可拆成 `*_ready_Z + *_resources_Z`

---

## 5. 函数体里的禁忌

下面这些做法应尽量避免：

### 5.1 禁止长期保留超长手写 Assert

如果一个 `Assert` 超过 30~50 行，优先考虑抽谓词。

### 5.2 不要在函数体断言里混入过多程序变量

例如直接大量写：

- `e`
- `two`
- `ws->...`

混在长断言里，容易触发：

- `cannot find the program variable ... in assertion`

解决方式：

- 在谓词里尽量只传必要数学参数
- 地址资源留在资源谓词里表达

### 5.3 不要跨太多语句维护一个断言

最好每 1~3 条运算就收一次块。

---

## 6. 当前实践结论

截至目前，`ellipse.c` 的实践已经说明：

1. `dir_norm -> dir_norm2`
   - 适合 `value + square` 模板

2. `center_dot_x / center_dot_y / center_dot`
   - 适合 `mul + mul + add` 模板
   - 单靠函数体长断言不稳定
   - 更适合抽成库层 `ready_resources` 谓词

3. `center_cross_x / center_cross_y / center_cross`
   - 预计适合 `mul + mul + sub` 模板

4. `raw.A`
   - 预计适合 `mul + mul + add` 模板

5. `raw.F`
   - 应拆成多个模板块，而不是一整段硬证

6. `center_dot` 最小 probe 的最新结论
   - 已新增最小文件：
     - `ellipse_center_dot_probe.c`
   - 该 probe 只保留：
     - `mul(center_dot_x)`
     - `mul(center_dot_y)`
     - `add(center_dot)`
   - 验证结果表明，首个失败点不是 `add(center_dot)` 之前的组合模板先坏，
     而是更早出现在第一条基础乘法：
     - `mul(dir_x, center.x) -> center_dot_x`
   - 因此应修正原先判断：
     - 不能直接从 `mul + mul + add` 模板开始收敛
     - 必须先把“单步 `mul` 固定模板”彻底做稳定
     - 然后再在其上叠加 `mul + mul + add` / `mul + mul + sub`

这意味着模板体系应明确分成两级：

- 基础层模板
  - `mul`
  - `neg`
  - `square`

- 组合层模板
  - `mul + mul + add`
  - `mul + mul + sub`

当前优先级应调整为：

1. 先修通单步 `mul` 模板
2. 再回到 `center_dot` 组合模板
3. 再推广到 `center_cross / raw.A / raw.F`

---

## 7. 推荐后续落地顺序

建议按这个顺序完善模板：

1. 先把单步 `mul` 模板修通  
   作为所有组合模板的基础样板

2. 再把 `center_dot` 模板修通  
   作为 `mul + mul + add` 样板

3. 再做 `center_cross`  
   作为 `mul + mul + sub` 样板

4. 再做 `neg_center_dot / center_cross2 / dir_norm2`  
   作为 `value + neg` / `value + square` 样板

5. 最后把 `raw.A / raw.F` 改成模板化块

---

## 8. 最小可复用模板清单

如果后续要整理成“固定写法文件”，建议最终收敛成这 5 类：

1. `rat_poly_mul_general` 单步模板
2. `rat_poly_neg`
3. `rat_poly_square_general`
4. `rat_poly_mul_general + rat_poly_mul_general + rat_poly_add_general`
5. `rat_poly_mul_general + rat_poly_mul_general + rat_poly_sub_general`

这 5 类足以覆盖当前 `ellipse.c` 主体的大部分结构。

---

## 9. 当前文档状态

本文档是第一版草稿。

后续每完成一个实际样板，应补两类内容：

1. 一个“成功案例”片段
2. 一个“常见错误”片段

这样最终可以演变成项目内稳定的 proof 编写规范。

---

## Supplement on July 19, 2026

Validated by minimal probes:

- `ellipse_center_dot_mul_probe.c`
- `ellipse_center_dot_probe.c`

Confirmed rule:

- For base-layer single-step `rat_poly_mul_general`, the output degree parameters
  should preferentially use the primitive spec formulas:
  - `rat_poly_mul_general_num_deg_Z(...)`
  - `rat_poly_mul_general_den_deg_Z(...)`
- Do not preferentially use semantically equivalent alias degree names at this layer.

Observed behavior:

- Alias degree forms may be mathematically equivalent.
- But the current verifier is stricter at base-layer precondition matching.
- Using the primitive degree formulas is more stable.

Revised template priority:

1. First stabilize base-layer templates:
   - single `mul`
   - single `neg`
   - single `square`
2. Then build combination-layer templates:
   - `mul + mul + add`
   - `mul + mul + sub`

## Supplement 2 on July 19, 2026

Validated during ellipse.c / aw.A debugging:

- The output slot resource shape must match the callee spec exactly.
- For at_poly_add_general / at_poly_sub_general, the output slot must be available as at_poly_undef_exists_Z(...) before the call.
- If a pre-resource package exposes that slot as at_poly_store_value_exists_Z(...), the proof may get stuck even when the arithmetic formulas are otherwise correct.

Concrete project lesson:

- at_ellipse_conic_raw_pre_resources_Z had exposed ws->raw.A as at_poly_store_value_exists_Z(...).
- But aw.A is later written by at_poly_add_general(...).
- This creates a structural mismatch at precondition derivation time.

Practical rule:

- For fields that are produced later inside the function, prefer exposing them in pre-resources as at_poly_undef_exists_Z(...).
- Do not encode their final computed value too early in the resource package.

Combined rule for stable local templates:

1. Match the output slot resource shape exactly (undef vs store_value).
2. Match degree formulas as primitively as possible at the proof boundary.
3. Only keep semantic aliases in outer library statements when they do not obstruct matching.

## Supplement 3 on July 19, 2026

Observed during continued ellipse.c proof work:

- A verifier failure line number may become stale after inserting local assert blocks.
- The reliable source of truth is the latest full failure block (Before unification, After unification, and the exact partial statement being executed), not the raw line number alone.

Practical debugging rule:

1. If the reported line number conflicts with the current file contents, trust the executed partial statement in the full log.
2. Re-check the current source file around that area before making edits.
3. For long proof chains, distinguish three failure classes before changing code:
   - normal precondition failure;
   - missing resource/feed failure;
   - verifier internal crash / access violation.

Another confirmed difficulty:

- For some local proof points, the verifier may fail not because the arithmetic formula is wrong, but because the needed program variables are not preserved in the immediate assertion context.
- In those cases, a very small local assert that explicitly mentions the exact program objects used by the next call can change the failure from a variable-tracking error back into an ordinary proof obligation.

Recommended handling order:

1. First restore a normal proof failure (instead of variable-tracking failure).
2. Then apply the fixed arithmetic template.
3. Only after that consider higher-level resource packaging.

## Supplement 4 on July 19, 2026

Additional difficulties seen while continuing `rat_ellipse_conic_raw`:

- `symexec` sometimes terminates with its own access-violation / internal crash before reaching a stable proof state.
- When that happens, the newest log file may be incomplete or may effectively leave a stale last-good failure location.
- Because of this, every meaningful verification check should use a fresh log filename and the result should be trusted only if the run completed normally.

Practical handling rule:

1. Separate verifier self-crash from ordinary proof failure before editing source.
2. If the run crashed, rerun once with a fresh log.
3. Only use the latest normally completed run as the basis for source changes.

Another repeated issue in `ellipse.c`:

- Long arithmetic chains are fragile when resource shape and degree formulas are written through too many semantic aliases at once.
- Local proof success has been more stable when the call boundary uses primitive degree formulas directly, even if outer library predicates keep higher-level semantic names.

Operational rule for the remaining `raw.C / raw.E / raw.F` work:

1. Keep geometry semantics at the outer spec / ensure layer.
2. Use local mechanical templates for `mul`, `add`, `sub`, and `square` inside the function body.
3. Prefer exact output-slot shape matching and primitive degree formulas over introducing new intermediate abstractions.

## Supplement 5 on July 19, 2026

New lessons confirmed while continuing `hyperbola.c`:

- For `rat_poly_*_general` chains, a proof failure may look like an arithmetic issue but actually come from missing logical bindings for program parameters.
- If an assertion or generated precondition mentions `one`, `two`, `t`, or similar program objects, the function contract must bind their value-level logical parameters in `With` and carry them through `Require`.
- A plain `rat_poly_store_exists_Z(...)` is not enough for `*_general` calls. At the call boundary, the verifier usually needs the stronger shape:
  - `*_call_ready_Z(...)`
  - workspace undef resource
  - output `rat_poly_undef_exists_Z(...)`
  - input `rat_poly_store_value_exists_Z(...)`

Confirmed practical rule for `With`:

1. Bind every program polynomial whose value will appear in later `Assert` formulas.
2. Do this before adding local call-boundary assertions.
3. If not, the verifier may fail with messages such as:
   - `cannot find the program variable one(...) in assertion`
   - `cannot find the program variable two(...) in assertion`

Confirmed practical rule for `div_general`:

- The logical `a / b` order in `rat_poly_div_general_call_ready_Z(...)` must match the concrete call exactly.
- If the numerator/denominator order is reversed in the assertion, the failure may still point to the original call site, even though the real issue is the handwritten precondition block.

Stable local template for one `rat_poly_div_general(ws, out, a, b)` call:

1. `rat_poly_div_general_call_ready_Z(a_value..., b_value..., a_deg..., b_deg...)`
2. `rat_poly_binary_workspace_core_undef_exists_Z(ws, ...)`
3. `rat_poly_undef_exists_Z(out, div_num_deg, div_den_deg)`
4. `rat_poly_store_value_exists_Z(a, ...)`
5. `rat_poly_store_value_exists_Z(b, ...)`

Operational advice:

- When migrating a function from `poly_frac_*` to `rat_poly_*_general`, do not partially switch only the C calls.
- Switch each step as a full package:
  - call form
  - `With` bindings
  - `Extern Coq` declarations
  - local precondition assert
- This is slower per step, but avoids mixed-state failures that are hard to interpret.
