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
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_arith_pure.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_core_abs_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Local Open Scope sac.

Lemma proof_of_rat_poly_copy_return_wit_1 : rat_poly_copy_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_poly_copy_val_Z av).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_poly_copy_val_Z_spec.
  - unfold rat_poly_store_Z.
    unfold rat_poly_copy_val_Z.
    simpl.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_from_arrays_return_wit_1_split_goal_1 : rat_poly_from_arrays_return_wit_1_split_goal_1.
Proof.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  eapply rat_poly_from_arrays_val_Z_spec.
  exact PreH3.
Qed.

Lemma proof_of_rat_poly_from_arrays_return_wit_1_split_goal_spatial : rat_poly_from_arrays_return_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_poly_store_Z.
  unfold rat_poly_from_arrays_val_Z.
  simpl.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_poly_from_arrays_return_wit_1 : rat_poly_from_arrays_return_wit_1.
Proof.
  right.
  hnf; intros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    eapply rat_poly_from_arrays_val_Z_spec.
    exact PreH3.
  - unfold rat_poly_store_Z.
    unfold rat_poly_from_arrays_val_Z.
    simpl.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_add_return_wit_1 : rat_poly_add_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_poly_add_val_Z av bv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_poly_add_val_Z_spec.
    exact PreH1.
  - unfold rat_poly_store_Z.
    unfold rat_poly_add_val_Z.
    unfold rat_poly_add_workspace_result_Z.
    unfold rat_poly_store_undef_Z, poly_store_undef_Z.
    simpl.
    Intros tmp3v.
    Exists tmp3v.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_sub_return_wit_1 : rat_poly_sub_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_poly_sub_val_Z av bv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_poly_sub_val_Z_spec.
    exact PreH1.
  - unfold rat_poly_store_Z.
    unfold rat_poly_sub_val_Z.
    unfold rat_poly_sub_workspace_result_Z.
    unfold rat_poly_store_undef_Z, poly_store_undef_Z.
    simpl.
    Intros tmp3v.
    Exists tmp3v.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_mul_return_wit_1 : rat_poly_mul_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_poly_mul_val_Z av bv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_poly_mul_val_Z_spec.
    exact PreH1.
  - unfold rat_poly_store_Z.
    unfold rat_poly_mul_val_Z.
    simpl.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_div_return_wit_1 : rat_poly_div_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_poly_div_val_Z av bv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_poly_div_val_Z_spec.
    exact PreH1.
  - unfold rat_poly_store_Z.
    unfold rat_poly_div_val_Z.
    simpl.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_square_return_wit_1 : rat_poly_square_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_poly_square_val_Z av).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_poly_square_val_Z_spec.
    exact PreH3.
  - unfold rat_poly_store_Z.
    unfold rat_poly_square_val_Z.
    simpl.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_neg_return_wit_1 : rat_poly_neg_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_poly_neg_val_Z av).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_poly_neg_val_Z_spec.
    exact PreH3.
  - unfold rat_poly_store_Z.
    unfold rat_poly_neg_val_Z.
    simpl.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_is_zero_return_wit_1_split_goal_1 : rat_poly_is_zero_return_wit_1_split_goal_1.
Proof.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  apply rat_poly_is_zero_spec_R_intro.
  exact PreH1.
Qed.

Lemma proof_of_rat_poly_is_zero_return_wit_1_split_goal_spatial : rat_poly_is_zero_return_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_poly_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_poly_is_zero_return_wit_1 : rat_poly_is_zero_return_wit_1.
Proof.
  right.
  hnf; intros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_poly_is_zero_spec_R_intro.
    exact PreH1.
  - unfold rat_poly_store_Z.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_eq_return_wit_1_split_goal_1 : rat_poly_eq_return_wit_1_split_goal_1.
Proof.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  eapply rat_poly_eq_result_spec_R_intro.
  - exact PreH2.
  - exact PreH1.
Qed.

Lemma proof_of_rat_poly_eq_return_wit_1_split_goal_spatial : rat_poly_eq_return_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_poly_store_Z.
  unfold rat_poly_eq_workspace_result_Z.
  unfold rat_poly_store_undef_Z, poly_store_undef_Z.
  simpl.
  Intros tmp3v.
  Exists tmp3v.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_poly_eq_return_wit_1 : rat_poly_eq_return_wit_1.
Proof.
  right.
  hnf; intros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    eapply rat_poly_eq_result_spec_R_intro.
    + exact PreH2.
    + exact PreH1.
  - unfold rat_poly_store_Z.
    unfold rat_poly_eq_workspace_result_Z.
    unfold rat_poly_store_undef_Z, poly_store_undef_Z.
    simpl.
    Intros tmp3v.
    Exists tmp3v.
    sepcon_assoc_change.
    cancel.
Qed.
