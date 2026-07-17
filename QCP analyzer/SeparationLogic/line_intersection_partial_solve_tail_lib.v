Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_geo_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_geo_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Logic.SeparationLogic.ProofTheory.DerivedRules.
Require Import Logic.SeparationLogic.ProofTheory.SeparationLogic.
Require Import Logic.PropositionalLogic.ProofTheory.Intuitionistic.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.angle_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_intersection_frame_lib.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Ltac break_line_intersection_hyps :=
  repeat match goal with
  | H : line_intersection_dims_ok_Z _ _ |- _ =>
      unfold line_intersection_dims_ok_Z in H
  | H : line_intersection_input_wf_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold line_intersection_input_wf_Z in H
  | H : line_intersection_all_int_safe_Z _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold line_intersection_all_int_safe_Z in H
  | H : line_x_pre_int_safe_Z _ _ _ _ _ _ _ _ |- _ =>
      unfold line_x_pre_int_safe_Z in H
  | H : line_y_pre_int_safe_Z _ _ _ _ _ _ _ _ |- _ =>
      unfold line_y_pre_int_safe_Z in H
  | H : line_det_int_safe_Z _ _ _ _ _ _ _ _ |- _ =>
      unfold line_det_int_safe_Z in H
  | H : rat_line_wf_Z _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_line_wf_Z in H
  | H : _ /\ _ |- _ =>
      destruct H
  end.

Ltac solve_line_intersection_side_conditions :=
  break_line_intersection_hyps;
  repeat match goal with
  | |- rat_poly_pair_wf_Z _ _ _ _ _ _ =>
      unfold rat_poly_pair_wf_Z; split; assumption
  end;
  try tauto;
  try lia.

Ltac subst_line_intersection_aliases :=
  repeat match goal with
  | H : ?x = ?y |- _ =>
      first [ is_var x; subst x | is_var y; subst y ]
  end.

Ltac normalize_line_intersection_degrees :=
  repeat match goal with
  | |- context [?n + ?n - 1] =>
      replace (n + n - 1) with (2 * n - 1) by lia
  | |- context [2 * ?n - 1 + (2 * ?m - 1) - 1] =>
      replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia
  | |- context [2 * ?m - 1 + (2 * ?m - 1) - 1] =>
      replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia
  | |- context [2 * (2 * ?m - 1) - 1] =>
      replace (2 * (2 * m - 1) - 1) with (4 * m - 3) by lia
  | |- context [2 * ?n + 2 * ?m - 3 + (4 * ?m - 3) - 1] =>
      replace (2 * n + 2 * m - 3 + (4 * m - 3) - 1) with (2 * n + 6 * m - 7) by lia
  | |- context [4 * ?m - 3 + (2 * ?n + 2 * ?m - 3) - 1] =>
      replace (4 * m - 3 + (2 * n + 2 * m - 3) - 1) with (2 * n + 6 * m - 7) by lia
  end.
Ltac solve_line_intersection_store_goal :=
  unfold line_intersection_init_frame_Z,
    line_intersection_xpre_frame_Z,
    line_intersection_xpre_rest_frame_Z,
    line_intersection_ypre_frame_Z,
    line_intersection_xdiv_frame_Z,
    line_intersection_ydiv_frame_Z,
    line_intersection_before_xdiv_Z,
    line_intersection_before_ydiv_Z,
    line_intersection_result_frame_Z;
  unfold poly_frac_sub_call_frame_Z,
    poly_frac_div_call_frame_Z;
  unfold poly_arith_model.rat_line_store_Z;
  normalize_line_intersection_degrees;
  sepcon_assoc_change;
  repeat cancel.

Ltac split_line_intersection_concl :=
  repeat match goal with
  | |- _ |-- _ && _ =>
      apply _derivable1_andp_intros
  end.

Lemma line_intersection_partial_solve_wit_8_helper :
  line_intersection_impl_partial_solve_wit_8.
Proof.
  red.
  intros _.
  red.
  intros.
  subst_line_intersection_aliases.
  split_pure_spatial.
  - solve_line_intersection_store_goal.
  - entailer!; try assumption; try lia.
Qed.

Lemma line_intersection_partial_solve_wit_9_helper :
  line_intersection_impl_partial_solve_wit_9.
Proof.
  red.
  intros _.
  red.
  intros.
  subst_line_intersection_aliases.
  split_pure_spatial.
  - solve_line_intersection_store_goal.
  - entailer!; try assumption; try lia.
Qed.

Lemma line_intersection_partial_solve_wit_10_helper :
  line_intersection_impl_partial_solve_wit_10.
Proof.
  red.
  intros _.
  red.
  intros.
  subst_line_intersection_aliases.
  split_pure_spatial.
  - solve_line_intersection_store_goal.
  - entailer!; try assumption; try lia.
Qed.

Lemma line_intersection_partial_solve_wit_11_helper :
  line_intersection_impl_partial_solve_wit_11.
Proof.
  red.
  intros _.
  red.
  intros.
  subst_line_intersection_aliases.
  split_pure_spatial.
  - solve_line_intersection_store_goal.
  - entailer!; try assumption; try lia.
Qed.
