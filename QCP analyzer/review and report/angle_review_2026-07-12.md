# Angle Review Report

Date: 2026-07-12

## Findings

1. High: the case is still not verification-complete.
   `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/angle_proof_manual.v`
   still contains `43` occurrences of `Proof. Abort.` and `9` occurrences of
   `Proof. Admitted.`. The unfinished witnesses start immediately at lines
   `28`, `67`, `82`, `100`, `124`, `130`, `142`, `160`, and `175`, covering
   `line_angle_impl` witness obligations from `wit_1` through
   `return_wit_1`.

2. High: current `coqc` success does not mean the manual proof is finished.
   `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/angle_goal.v`
   still exposes witness obligations as generated `Axiom` declarations around
   lines `2143` to `2163`, and the manual file is still a skeleton with
   placeholders. So this round restored a compilable state, not a final-check
   state.

3. Medium: the latest C-side contract refactor fixed the local symexec
   instability, but it only addresses VC shape, not proof completion.
   In `QCP_examples/QCP_demos_LLM/cartesian_geometry_analyzer/angle.c`,
   the `poly_frac_sub` / `poly_frac_mul` transition now uses a packaged
   temporary-buffer assertion and then immediately re-expands to a
   call-ready assertion. This is enough for symbolic execution to finish, but
   all downstream witness proofs still need to be written.

## Verification Snapshot

- `symexec` on
  `QCP_examples/QCP_demos_LLM/cartesian_geometry_analyzer/angle.c`
  completed successfully after the latest contract change.
- `coqc` passed for:
  - `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/angle_goal.v`
  - `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/angle_proof_auto.v`
  - `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/angle_proof_manual.v`
  - `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/angle_goal_check.v`
- This compile result is only a consistency check. It is not equivalent to
  finishing the manual proof or passing repository final-check.

## Cleanup

- Removed all current contents under `.tmp`.
- Removed artifact count: `323`.
- Kept the `.tmp` directory itself.

## Recommended Next Step

Finish `angle_proof_manual.v` witness-by-witness, starting from the lowest
numbered unfinished witness and treating the current C-side state as frozen
until the proof phase is complete.
