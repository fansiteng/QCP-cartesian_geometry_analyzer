# Rat Geo Progress Report

Date: 2026-07-10

## Scope

This round focused on `line_intersection_impl` in `QCP_examples/QCP_demos_LLM/cartesian_geometry_analyzer/line_intersection.c` and its generated/handwritten Coq artifacts.

## Summary

- Fixed the C-side internal contract structure so symbolic execution no longer generates unusable VCs for the line-intersection pipeline.
- Refreshed `rat_geo_goal.v`, `rat_geo_proof_auto.v`, `rat_geo_proof_manual.v`, and `rat_geo_goal_check.v` by rerunning symbolic execution.
- Recompiled the refreshed `.v` files so Coq no longer imports stale `.vo` artifacts.
- Restored the previously completed manual proof for `proof_of_line_intersection_impl_entail_wit_1` into the new proof skeleton.

## Root Cause Analysis

### 1. Old internal `Assert` blocks dropped live frame

The earlier version of `line_intersection_impl` described only the immediate operands of the next callee. That caused symbolic execution to lose:

- remaining `rat_line_store_Z` resources for `l1` and `l2`
- local alias equalities for pointers such as `l1_C`, `l2_B`, `out_x`, `out_y`
- workspace resources that were still live across later calls

As a result, the old generated VC for `line_intersection_impl_entail_wit_2` effectively asked Coq to manufacture `l1_C`, `l2_B`, and `tmp_mul2` resources from a context that only mentioned `tmp_mul1`, `l1_B`, and `l2_C`.

### 2. `symexec` refresh required explicit strategy folder setup

The successful symbolic-execution refresh required `--strategy-folder-path`, otherwise the tool can fail with:

- `fatal error: strategy_folder_path is not set`

### 3. Refreshed `.v` files required recompiling `.vo`

After refreshing `rat_geo_goal.v` and `rat_geo_proof_auto.v`, Coq initially still saw old environments through stale `.vo` files. Recompiling the refreshed generated files fixed the mismatch.

## Changes Made

### C-side changes

Updated intermediate `Assert` blocks in `line_intersection_impl` to preserve the live frame across the whole computation:

- preserved `rat_line_store_Z` for both input lines
- preserved previously computed temporary polynomial stores when they remain live
- preserved local pointer-equality facts such as `tmp_mul1 == &(ws->tmp_mul1)` and `l1_A == &(l1->A)`
- preserved workspace alias facts for `sub_tmp1`, `sub_tmp2`, `out_x`, and `out_y`

This changed the generated VCs from "missing-resource" form to normal proof obligations.

### Coq-side changes

Updated `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_manual.v`:

- reintroduced the helper imports used by the existing manual script
- restored the helper tactics
- restored the completed proof of `proof_of_line_intersection_impl_entail_wit_1`

The rest of the file is still largely in generated placeholder state.

## Verification Status

### Symbolic execution

Symbolic execution of `QCP_examples/QCP_demos_LLM/cartesian_geometry_analyzer/line_intersection.c` completed successfully on 2026-07-10.

### Coq compilation

The following files compile successfully with:

`D:\Coq-Platform~8.20~2025.01\bin\coqc.exe`

- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_goal.v`
- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_auto.v`
- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_goal_check.v`

Note: `rat_geo_proof_manual.v` currently compiles only because the generated skeleton still contains placeholders.

## Current Proof State

In `rat_geo_proof_manual.v`:

- `proof_of_line_intersection_impl_entail_wit_1` has been restored as a real proof.
- the next meaningful target is `proof_of_line_intersection_impl_entail_wit_2`
- the file still contains:
  - `13` occurrences of `Proof. Admitted.`
  - `69` occurrences of `Proof. Abort.`

So the manual proof is not complete.

## Generated Artifacts

Current refreshed artifacts:

- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_goal.v`
- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_auto.v`
- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_manual.v`
- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_goal_check.v`

Backup artifacts currently present:

- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_manual_backup1.v`
- `SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_manual_backup2.v`

`rat_geo_proof_manual_backup2.v` is an empty backup produced during a failed refresh attempt.

## Recommended Next Steps

1. Replace `Proof. Admitted.` and `Proof. Abort.` in `rat_geo_proof_manual.v` with actual witness proofs.
2. Start with `proof_of_line_intersection_impl_entail_wit_2`, because the new VC is now structurally sane.
3. Continue through the later witness groups in dependency order rather than proving them in file order blindly.
4. After all manual proofs are completed, rerun:
   - `coqc rat_geo_goal.v`
   - `coqc rat_geo_proof_auto.v`
   - `coqc rat_geo_proof_manual.v`
   - `coqc rat_geo_goal_check.v`
5. Only then perform repository-level final check.

## Useful Commands

### Symbolic execution refresh

```powershell
& 'C:\Users\CodexSandboxOnline\.codex\.sandbox\cwd\22c6e8f8935e593f\win-binary\symexec.exe' `
  --gen-and-backup `
  --strategy-folder-path 'QCP_examples/QCP_demos_LLM/cartesian_geometry_analyzer' `
  --goal-file 'SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_goal.v' `
  --proof-auto-file 'SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_auto.v' `
  --proof-manual-file 'SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_manual.v' `
  --coq-logic-path 'SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer' `
  -slp 'QCP_examples/QCP_demos_LLM/' 'SimpleC.EE.QCP_demos_LLM' `
  -IQCP_examples/QCP_demos_LLM/ `
  --input-file 'QCP_examples/QCP_demos_LLM/cartesian_geometry_analyzer/line_intersection.c' `
  --no-exec-info
```

### Compile generated and manual files

```powershell
$coqc = 'D:\Coq-Platform~8.20~2025.01\bin\coqc.exe'
$coqArgs = @()
foreach ($line in Get-Content '_CoqProject') {
  foreach ($tok in ($line -split '\s+')) {
    if ($tok) { $coqArgs += $tok }
  }
}

& $coqc @coqArgs 'SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_goal.v'
& $coqc @coqArgs 'SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_auto.v'
& $coqc @coqArgs 'SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_proof_manual.v'
& $coqc @coqArgs 'SeparationLogic/examples/QCP_demos_LLM/cartesian_geometry_analyzer/rat_geo_goal_check.v'
```
