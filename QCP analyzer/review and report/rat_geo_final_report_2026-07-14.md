# rat_geo / line_intersection final report

日期：2026-07-14

## 范围

本报告只覆盖 `cartesian_geometry_analyzer` 中两条直线交点函数 `line_intersection` / `rat_geo` 这一段的收尾状态。

本报告不覆盖 `angle.c` / `angle_proof_manual.v` 的最终完成状态。

## 本轮实际修改

1. `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/line_intersection_frame_lib.v`

   修正了 `line_intersection_init_frame_Z` 的封装边界：`sub_tmp1` / `sub_tmp2` 的指针 store 不再放进 init frame，只保留数组资源。原因是生成 VC 已经把这两个指针 store 单独列出，如果 frame 内也包含，会形成重复资源，导致 `wit3` 以及后续空间目标难以收掉。

   同时去掉了 `rat_point_store_undef_Z_swap` 中对 forbidden lemma `logic_equiv_sepcon_comm` 的直接调用，改为结构化重排和 `cancel`。

2. `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_manual.v`

   保留并完成 `proof_of_line_intersection_impl_entail_wit_1` 到 `proof_of_line_intersection_impl_entail_wit_12`。

   删除了不应留在 manual 中的 `Abort` stub，并移除了和生成文件 `rat_geo_proof_auto.v` 冲突的 `proof_of_line_intersection_impl_return_wit_1` 手写版本。

## 编译检查

使用 `D:\Coq-Platform~8.20~2025.01\bin\coqc.exe` 和 `_CoqProject` 参数。

最近一次依赖顺序编译结果：

| 文件 | 结果 | 耗时 |
| --- | --- | ---: |
| `line_intersection_frame_lib.v` | success | 13.0s |
| `rat_geo_goal.v` | success | 5.1s |
| `rat_geo_proof_auto.v` | success | 2.3s |
| `rat_geo_proof_manual.v` | success | 104.9s |
| `rat_geo_goal_check.v` | success | 2.1s |

说明：`line_intersection_frame_lib.v` 刷新后，必须按 `goal -> proof_auto -> proof_manual -> goal_check` 顺序重编译；否则会出现 `inconsistent assumptions`。

## 文本审计

审计目标：

```text
SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_manual.v
SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/line_intersection_frame_lib.v
```

审计结果：

| 检查项 | 结果 |
| --- | --- |
| `Admitted` | 无命中 |
| `Abort` | 无命中 |
| `Axiom` | 无命中 |
| `intro_until_entail` | 无命中 |
| forbidden lemma 列表 | 无命中 |

生成文件状态：

| 文件 | 工具生成项 |
| --- | --- |
| `rat_geo_goal.v` | 35 个生成的 `Axiom` |
| `rat_geo_proof_auto.v` | 23 个生成的 `Proof. Admitted.` |

这些位于生成文件中，按当前 final-check 规则只识别和记录，不手工修改；本轮清理目标是正式手写 proof manual 和 helper lib。

## 当前结论

`line_intersection` 这一段的手写 entail witness 已经完成，`rat_geo_goal_check.v` 已经通过编译。

正式手写文件 `rat_geo_proof_manual.v` 和 helper lib `line_intersection_frame_lib.v` 当前没有 `Admitted`、`Abort`、额外 `Axiom` 或 forbidden lemma。

本轮报告阶段没有重新运行 symexec，因为这次最后的修改只涉及 Coq proof/helper proof body，没有修改 `.c` annotation 或生成文件源码。若后续修改 `line_intersection.c`，必须重新 symexec 并按依赖顺序重新编译。

## 遗留事项

1. `.tmp/SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/` 下仍保留了大量 probe/debug 文件。本轮没有删除，因为当前 IDE 仍打开了其中的探针文件，且这些文件对复盘证明过程有价值。进入最终 `done` 前应集中清理 `.tmp` 与 `.aux`。

2. `rat_geo_proof_auto.v` 中仍有工具生成的 `Proof. Admitted.`。这不属于手写 manual 的未完成证明，但如果后续要求“连生成 auto 文件也不能有任何 Admitted”，那需要单独设计一轮处理策略，不能手改生成文件。

3. `rat_geo_proof_manual.v` 编译耗时约 105 秒，主要原因是 VC 体量大、空间资源和纯条件展开多。后续新增几何函数时应继续保持 predicate 封装边界清晰，避免把底层数组和指针资源反复展开到每个 witness。
