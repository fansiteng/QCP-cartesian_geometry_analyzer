# ellipse proof_manual 模板化计划与经验记录

日期：2026-07-23
对象：`ellipse_proof_manual.v`

## 1. 什么时候看这份报告

当一个 `*_proof_manual.v` 里出现大量 `Admitted.`，尤其是这些目标来自：

- 分式四则运算的 `partial_solve_wit_*_pure`；
- `entail_wit_*` 的空间 frame 包装；
- `return_wit_*` 的结果结构打包；
- 目标数量很多，但每条看起来都只是 add/sub/mul/div/square 的重复变体。

这份报告的目的不是记录每条 proof，而是总结如何批量识别模式，避免一条一条手工填。

## 2. 当前 ellipse_proof_manual 的初步分布

当前生成的 `ellipse_proof_manual.v` 中：

- `Admitted.` 总数：98
- `Abort.` 总数：355
- `Abort.` 大多是工具生成的 split 子目标模板，不等于最终必须单独完成的主目标。

按函数/目标类型分组：

- `rat_ellipse_conic_raw_partial_solve`：43 个
- `rat_ellipse_conic_raw_entail`：25 个
- `rat_ellipse_param_point_impl_partial_solve`：16 个
- `rat_ellipse_param_point_impl_entail`：7 个
- `rat_ellipse_missed_point_partial_solve`：4 个
- 三个 return 目标：各 1 个

初步判断：主要工程量不是 98 个完全不同的数学证明，而是几类重复模板。

## 3. 目标类型初步分类

### 3.1 partial_solve_wit_*_pure

这类目标通常用于证明下一次函数调用的前置条件，包括：

- `rat_poly_add_general_call_ready_Z`
- `rat_poly_sub_general_call_ready_Z`
- `rat_poly_mul_general_call_ready_Z`
- `rat_poly_div_general_call_ready_Z`
- `rat_poly_square_general_call_ready_Z`
- 指针非空条件，例如 `&(... field ...) <> 0`

典型结构是：

```coq
Definition xxx_partial_solve_wit_k_pure :=
  (forall ..., PRE |-- pure_precondition) \/
  (forall ..., FRAME |-- frame_condition) \/
  ...
```

工具生成的主 lemma 往往只需要选中某个 split 分支：

```coq
Lemma proof_of_xxx_partial_solve_wit_k_pure : xxx_partial_solve_wit_k_pure.
Proof.
  right.
  apply proof_of_xxx_partial_solve_wit_k_pure_split_goal_1.
Qed.
```

但具体选 `left/right` 的层数要根据 split 子目标数量判断，不能盲套。

### 3.2 entail_wit_*

这类目标多半是一次函数调用之后，把输出资源和剩余 workspace 重新包装成下一阶段 frame。

常见处理思路：

- 如果只是分式运算的 store/workspace 重排，优先尝试 `pre_process; repeat cancel`。
- 如果有纯条件，使用 `split_pure_spatial` 后分开处理。
- 空间部分应该走 frame wrapper，不应展开到底层数组。

### 3.3 return_wit_*

这类目标数量少，通常涉及最终结果 frame 和几何语义 spec。

处理策略：

- 先确认 return 目标是否只是 `result_frame` 的空间包装；
- 如果涉及 `rat_ellipse_*_spec_val_R`，数学语义应在 Coq 层证明，不应回头改 `.c` 加巨型 assert；
- return 目标不要优先处理，先把 partial/entail 的重复模板跑通。

## 4. 当前最有希望批量化的模板

### 4.1 call_ready 纯目标模板

预计可以定义一个局部 tactic，例如：

```coq
Ltac solve_ellipse_call_ready :=
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end;
  try solve [apply derivable1s_coq_prop_r; auto; try lia].
```

后续需要根据失败情况逐步加入：

- 展开 `rat_poly_*_general_call_ready_Z`；
- 展开 ellipse 局部 ready predicate；
- 使用已有 `*_spec_R` 前提；
- 对 degree 公式使用 `lia`。

要求：这个 tactic 必须轻量，不允许引入 `entailer!` 或大规模 `unfold *`。

### 4.2 partial_solve 主目标组合模板

如果 split 子目标已经证明，主目标通常是纯逻辑组合：

```coq
Proof.
  right. (* 或 left/right/right，取决于 Definition 的 \/ 结构 *)
  apply proof_of_xxx_split_goal_i.
Qed.
```

计划先用脚本统计每个 `partial_solve_wit_k_pure` 的分支数量和哪一个 split 子目标最容易证明，再批量替换主目标。

### 4.3 空间 frame 目标模板

预计形式：

```coq
Proof.
  pre_process.
  repeat cancel.
Qed.
```

如果失败，说明 frame wrapper 里某个阶段资源没有按同一层次表达。此时先看是不是 `.c`/strategy 的 frame 命名问题，不要直接展开底层数组硬拆。

## 5. 当前观察到的重复模式

`partial_solve` 目标按四则运算大致分布如下：

- 单步 `mul` 最多，尤其在 `conic_raw` 中；
- 单步 `square` 目标较少，但形式最规整，适合作为第一个测试模板；
- `add/sub` 目标通常会携带之前一步的 `spec_R`，需要能从已有 spec 推出下一步 call_ready；
- `div` 目标较少但表达式较长，建议放在基础模板稳定后再处理；
- `conic_raw` 后半部分存在 `mid_mid` 风格目标，证明时要避免把两个中间量同时展开到底层。

## 6. 初始推进顺序建议

1. 先处理 `rat_ellipse_missed_point_partial_solve_wit_1..4`。
   这组只有 4 个，结构简单，可以验证 `solve_ellipse_call_ready` 是否靠谱。

2. 再处理 `rat_ellipse_param_point_impl_partial_solve_wit_1..16`。
   这组基本覆盖 square/add/sub/mul/div，但比 conic_raw 短，适合完善模板。

3. 然后处理 `rat_ellipse_conic_raw_partial_solve_wit_1..43`。
   这里数量最多，必须依赖模板，否则会变成逐条手工工程。

4. 最后处理 `entail` 和 `return`。
   因为这些可能更依赖空间 frame 和几何语义，应该在纯 call_ready 模板稳定后再做。

## 7. 禁止事项

- 不要用 `entailer!`。
- 不要对整个目标 `unfold *`。
- 不要把 record projection 或复杂嵌套表达式塞进新 tactic。
- 不要为了一个 proof 修改已经通过的 `.c` 或 strategies，除非确认是 annotation 语义错误。
- 不要一条一条临时打补丁；先归类，再批量替换。

## 8. 下一步工作记录区

后续每跑通一种 proof 模板，就追加到这里：

- 模板名称；
- 适用目标；
- 成功 proof 片段；
- 不适用的反例；
- 是否会导致 coqc 变慢。

## 8.1 新 skeleton 观察：不是所有 Abort 都要证明

本轮 clean rebuild 后，`ellipse_proof_manual.v` 可以正常编译，当前统计仍是：

- `Admitted.`：98 个
- `Abort.`：355 个
- `Axiom`：0 个

这次需要特别区分两类 `Abort`：

1. `partial_solve_wit_*_pure_split_goal_i`

这些 split goal 通常来自一个大的析取目标：

```coq
Definition xxx_partial_solve_wit_k_pure :=
  branch_1 \/ branch_2 \/ branch_3 \/ ...
```

所以不是所有 split goal 都必须证明。实际填 proof 时通常做法是：

```coq
Lemma proof_of_xxx_partial_solve_wit_k_pure_split_goal_1 : ... .
Proof.
  (* 证明最容易的那个分支，通常是当前 call_ready + 指针非空 *)
Qed.

Lemma proof_of_xxx_partial_solve_wit_k_pure : ... .
Proof.
  left.  (* 或 right; left 等，取决于选中的分支位置 *)
  apply proof_of_xxx_partial_solve_wit_k_pure_split_goal_1.
Qed.
```

因此，对 `partial_solve` 来说，355 个 `Abort` 不能直接理解成 355 个必须完成的证明。每个 admitted 主目标只需要选一个可证明分支。

2. `entail_wit_*_split_goal_i` 和 `return_wit_*_split_goal_i`

这些通常不是可选分支，而是同一个 entailment 的纯条件和空间条件拆分。典型结构是：

```coq
RHS = “ pure condition ” && spatial_frame
```

这时通常需要同时完成：

- `split_goal_1` / `split_goal_2` / ...：纯条件或数学 spec；
- `split_goal_spatial`：空间 frame 包装；
- 主 lemma：把纯条件和空间条件重新组合。

所以 `entail` / `return` 的 split goal 不能按 partial_solve 的“只选一个分支”理解。

## 8.2 当前 split 数量结构

新 skeleton 的 split 分布如下：

- `rat_ellipse_missed_point_partial_solve`：4 个主目标，每个都有 5 个 split goal。
- `rat_ellipse_param_point_impl_partial_solve`：16 个主目标，前 3 个 split goal 总是存在，wit 2 之后大多还有 split 4/5。
- `rat_ellipse_conic_raw_partial_solve`：43 个主目标，split 1/2/3 总是存在，split 4 基本存在，split 5 只在后半复杂阶段出现。
- `rat_ellipse_param_point_impl_entail`：7 个主目标，每个都有 spatial split，wit 1 额外有 split_goal_1。
- `rat_ellipse_conic_raw_entail`：25 个主目标，每个都有 spatial split，部分 wit 额外有多个 pure split。
- `return`：3 个主目标，每个都有 pure split 和 spatial split。

模板化优先级应调整为：

1. 先为 `partial_solve` 选最容易的一个分支，优先尝试 `split_goal_1`。
2. 证明对应主 lemma 只做 `left/right` 分支选择。
3. 再处理 `entail` 的 spatial split。
4. 最后处理 `return` 的几何语义 split。

## 8.3 partial_solve 的首选模板

`partial_solve` 的 `split_goal_1` 通常长这样：

```coq
PRE |--
  “ rat_poly_*_general_call_ready_Z ... ” &&
  “ pointer_1 <> 0 ” &&
  “ pointer_2 <> 0 ” &&
  ...
```

这类目标通常依赖函数前置条件中的高层 ready predicate，例如：

- `rat_ellipse_param_call_ready_val_Z`
- `rat_ellipse_missed_point_call_ready_val_Z`
- `rat_ellipse_conic_raw_initial_ready_val_Z`
- 各阶段 `rat_ellipse_conic_raw_*_ready_val_Z`

证明策略应是轻量展开 ready predicate，而不是展开 workspace frame。

预期模板：

```coq
Proof.
  unfold <current_split_goal_definition>.
  intros.
  repeat apply derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    (* unfold 对应 ready predicate；拆 PreH；exact / tauto / auto *)
  - apply derivable1s_coq_prop_r; field_simplify_addr; congruence.
  - apply derivable1s_coq_prop_r; field_simplify_addr; congruence.
Qed.
```

注意：上面只是结构模板，具体 tactic 名称要以当前工程中已有 lemma/tactic 为准。不要直接使用 `entailer!`。

## 8.4 entail/return 的空间模板

`entail` 和 `return` 的 `_split_goal_spatial` 通常是 frame 包装目标。优先尝试：

```coq
Proof.
  pre_process.
  repeat cancel.
Qed.
```

如果这一步失败，先检查是否是 frame predicate 层次不一致，不要立刻展开到底层数组。尤其是 `ellipse_conic_raw` 中的 record/value frame，如果上游缺了某个 `*_num_deg_Z` / `*_den_deg_Z` helper，会让空间目标变得不可匹配。

## 8.5 clean rebuild 暴露出的 proof 前置经验

本轮发现 `symexec` 成功后，`ellipse_goal.v` 仍可能引用缺失的 Coq helper，例如：

```coq
ellipse_raw_a_num_deg_Z
ellipse_raw_a_den_deg_Z
ellipse_raw_d_core_num_deg_Z
ellipse_raw_d_core_den_deg_Z
```

这些不是 proof_manual 里应该临时绕过的问题，而是 record/value lib 的接口闭包问题。每个 value 层语义项如果会进入 `rat_poly_store_value_exists_Z`，都必须有匹配的 degree helper。否则后面的 proof 模板会在未定义名称、错误 degree 或 frame mismatch 上浪费时间。

以后进入 proof_manual 前必须先确认：

```text
coqc *_goal.v
coqc *_proof_auto.v
coqc *_proof_manual.v
coqc *_goal_check.v
```

全部通过，并且 `.vo` 时间戳最新。只有这条链通过后，才开始总结和填写 proof_manual 模板。
