Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Reals.Reals.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_hyperbola_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope R_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_arith_pure.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_core_abs_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_line_abs_lib.
Require Import
      SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_hyperbola_abs_lib.
Local Open Scope sac.

Lemma proof_of_rat_hyperbola_from_coeffs_return_wit_1 : rat_hyperbola_from_coeffs_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_hyperbola_from_coeffs_val_Z cv rv iv dxv dyv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold rat_hyperbola_from_coeffs_spec_Z, rat_hyperbola_from_coeffs_val_Z.
    simpl.
    repeat split; reflexivity.
  - unfold rat_point_store_Z, rat_hyperbola_store_Z.
    unfold rat_hyperbola_from_coeffs_val_Z, rat_point_from_coords_val_Z.
    simpl.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_hyperbola_param_point_entail_wit_1 : rat_hyperbola_param_point_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold rat_hyperbola_param_point_guard_Z in *.
    tauto.
  - unfold rat_hyperbola_store_Z.
    unfold rat_hyperbola_param_one_plus_t2_val_Z,
           rat_hyperbola_param_one_minus_t2_val_Z,
           rat_hyperbola_param_two_t_val_Z.
    unfold rat_hyperbola_param_t2_val_Z.
    unfold rat_point_store_undef_Z.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_hyperbola_param_point_entail_wit_2 : rat_hyperbola_param_point_entail_wit_2.
Proof.
  right.
  hnf; intros.
  unfold rat_hyperbola_store_Z.
  unfold rat_hyperbola_param_real_alpha_val_Z,
         rat_hyperbola_param_imag_beta_val_Z.
  unfold rat_hyperbola_param_alpha_val_Z,
         rat_hyperbola_param_beta_val_Z,
         rat_hyperbola_param_one_plus_t2_val_Z,
         rat_hyperbola_param_one_minus_t2_val_Z,
         rat_hyperbola_param_two_t_val_Z.
  unfold rat_hyperbola_param_t2_val_Z.
  unfold rat_point_store_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_hyperbola_param_point_entail_wit_3 : rat_hyperbola_param_point_entail_wit_3.
Proof.
  right.
  hnf; intros.
  unfold rat_hyperbola_store_Z.
  unfold rat_point_store_undef_Z.
  change
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "real_x")
      (rat_poly_mul_val_Z
        (rat_hyperbola_param_real_alpha_val_Z ev tv onev)
        (rhv_dir_x ev)))
  with
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "real_x")
      (rat_hyperbola_param_real_x_val_Z ev tv onev)).
  change
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "imag_x")
      (rat_poly_mul_val_Z
        (rat_hyperbola_param_imag_beta_val_Z ev tv onev twov)
        (rhv_dir_y ev)))
  with
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "imag_x")
      (rat_hyperbola_param_imag_x_val_Z ev tv onev twov)).
  change
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "x_shift")
      (rat_poly_sub_val_Z
        (rat_poly_mul_val_Z
          (rat_hyperbola_param_real_alpha_val_Z ev tv onev)
          (rhv_dir_x ev))
        (rat_poly_mul_val_Z
          (rat_hyperbola_param_imag_beta_val_Z ev tv onev twov)
          (rhv_dir_y ev))))
  with
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "x_shift")
      (rat_hyperbola_param_x_shift_val_Z ev tv onev twov)).
  change
    (rat_poly_sub_workspace_result_Z
      &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift")
      (rat_poly_mul_val_Z
        (rat_hyperbola_param_real_alpha_val_Z ev tv onev)
        (rhv_dir_x ev))
      (rat_poly_mul_val_Z
        (rat_hyperbola_param_imag_beta_val_Z ev tv onev twov)
        (rhv_dir_y ev)))
  with
    (rat_poly_sub_workspace_result_Z
      &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift")
      (rat_hyperbola_param_real_x_val_Z ev tv onev)
      (rat_hyperbola_param_imag_x_val_Z ev tv onev twov)).
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_hyperbola_param_point_entail_wit_4 : rat_hyperbola_param_point_entail_wit_4.
Proof.
  left.
  hnf; intros.
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end.
  - apply derivable1s_coq_prop_r.
    unfold rat_hyperbola_param_point_guard_Z in *.
    tauto.
  - apply derivable1s_coq_prop_r.
    unfold rat_hyperbola_param_point_guard_Z in *.
    tauto.
  - sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_hyperbola_param_point_entail_wit_5 : rat_hyperbola_param_point_entail_wit_5.
Proof.
  right.
  hnf; intros.
  unfold rat_hyperbola_store_Z.
  change
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "real_y")
      (rat_poly_mul_val_Z
        (rat_hyperbola_param_real_alpha_val_Z ev tv onev)
        (rhv_dir_y ev)))
  with
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "real_y")
      (rat_hyperbola_param_real_y_val_Z ev tv onev)).
  change
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "imag_y")
      (rat_poly_mul_val_Z
        (rat_hyperbola_param_imag_beta_val_Z ev tv onev twov)
        (rhv_dir_x ev)))
  with
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "imag_y")
      (rat_hyperbola_param_imag_y_val_Z ev tv onev twov)).
  change
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "y_shift")
      (rat_poly_add_val_Z
        (rat_poly_mul_val_Z
          (rat_hyperbola_param_real_alpha_val_Z ev tv onev)
          (rhv_dir_y ev))
        (rat_poly_mul_val_Z
          (rat_hyperbola_param_imag_beta_val_Z ev tv onev twov)
          (rhv_dir_x ev))))
  with
    (rat_poly_store_Z &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "y_shift")
      (rat_hyperbola_param_y_shift_val_Z ev tv onev twov)).
  change
    (rat_poly_add_workspace_result_Z
      &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift")
      (rat_poly_mul_val_Z
        (rat_hyperbola_param_real_alpha_val_Z ev tv onev)
        (rhv_dir_y ev))
      (rat_poly_mul_val_Z
        (rat_hyperbola_param_imag_beta_val_Z ev tv onev twov)
        (rhv_dir_x ev)))
  with
    (rat_poly_add_workspace_result_Z
      &(ws_pre # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift")
      (rat_hyperbola_param_real_y_val_Z ev tv onev)
      (rat_hyperbola_param_imag_y_val_Z ev tv onev twov)).
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_hyperbola_param_point_return_wit_1 : rat_hyperbola_param_point_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_hyperbola_param_point_val_Z ev tv onev twov).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_hyperbola_param_point_val_Z_spec.
    exact PreH2.
  - unfold rat_hyperbola_param_point_result_Z,
           rat_hyperbola_param_point_val_Z.
    unfold rat_hyperbola_param_out_x_val_Z,
           rat_hyperbola_param_out_y_val_Z.
    simpl.
    derivable1_refl_tac.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_1_pure : rat_hyperbola_param_point_partial_solve_wit_1_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_2_pure : rat_hyperbola_param_point_partial_solve_wit_2_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_3_pure : rat_hyperbola_param_point_partial_solve_wit_3_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_4_pure : rat_hyperbola_param_point_partial_solve_wit_4_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_5_pure : rat_hyperbola_param_point_partial_solve_wit_5_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_6_pure : rat_hyperbola_param_point_partial_solve_wit_6_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_7_pure : rat_hyperbola_param_point_partial_solve_wit_7_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_8_pure : rat_hyperbola_param_point_partial_solve_wit_8_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_9_pure : rat_hyperbola_param_point_partial_solve_wit_9_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_10_pure : rat_hyperbola_param_point_partial_solve_wit_10_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_11_pure : rat_hyperbola_param_point_partial_solve_wit_11_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_12_pure : rat_hyperbola_param_point_partial_solve_wit_12_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_13_pure : rat_hyperbola_param_point_partial_solve_wit_13_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_14_pure : rat_hyperbola_param_point_partial_solve_wit_14_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_15_pure : rat_hyperbola_param_point_partial_solve_wit_15_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_param_point_partial_solve_wit_16_pure : rat_hyperbola_param_point_partial_solve_wit_16_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_param_point_guard_Z in *.
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_missed_point_entail_wit_1 : rat_hyperbola_missed_point_entail_wit_1.
Proof.
  right.
  hnf; intros.
  unfold rat_hyperbola_store_Z, rat_point_store_Z.
  unfold rat_hyperbola_missed_real_x_val_Z, rat_hyperbola_missed_real_y_val_Z.
  simpl.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_hyperbola_missed_point_return_wit_1 : rat_hyperbola_missed_point_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_hyperbola_missed_point_val_Z ev).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    assert (Hadd : forall a b x,
      poly_eval_R (poly_add_val_Z a b) x =
      (poly_eval_R a x + poly_eval_R b x)%R).
    { intros; apply poly_add_val_Z_spec_R. }
    assert (Hsub : forall a b x,
      poly_eval_R (poly_sub_val_Z a b) x =
      (poly_eval_R a x - poly_eval_R b x)%R).
    { intros; apply poly_sub_val_Z_spec_R. }
    assert (Hmul : forall a b x,
      poly_eval_R (poly_mul_val_Z a b) x =
      (poly_eval_R a x * poly_eval_R b x)%R).
    { intros; apply poly_mul_val_Z_spec_R. }
    assert (Hneg : forall a x,
      poly_eval_R (poly_neg_val_Z a) x =
      (- poly_eval_R a x)%R).
    { intros; apply poly_neg_val_Z_spec_R. }
    assert (Hsquare : forall a x,
      poly_eval_R (poly_square_val_Z a) x =
      (poly_eval_R a x * poly_eval_R a x)%R).
    { intros; apply poly_square_val_Z_spec_R. }
    assert (Hcopy : forall a x,
      poly_eval_R (poly_copy_val_Z a) x = poly_eval_R a x).
    { intros; apply poly_copy_val_Z_spec_R. }
    assert (Hone : forall x, poly_eval_R (1%Z :: nil) x = 1%R).
    { intros; simpl; ring. }
    assert (Hzero : forall x, poly_eval_R (0%Z :: nil) x = 0%R).
    { intros; simpl; ring. }
    unfold rat_hyperbola_missed_point_spec_R.
    unfold rat_hyperbola_missed_point_shape_spec_R.
    unfold rat_hyperbola_point_spec_R.
    unfold rat_hyperbola_unit_spec_R.
    unfold rat_hyperbola_affine_point_spec_R.
    unfold rat_poly_eq_spec_R.
    unfold rat_hyperbola_missed_point_val_Z.
    cbv [rat_hyperbola_affine_x_val_Z
         rat_hyperbola_affine_y_val_Z
         rat_hyperbola_missed_out_x_val_Z
         rat_hyperbola_missed_out_y_val_Z
         rat_hyperbola_missed_real_x_val_Z
         rat_hyperbola_missed_real_y_val_Z
         rat_hyperbola_unit_sum_val_Z
         rat_poly_add_val_Z
         rat_poly_sub_val_Z
         rat_poly_mul_val_Z
         rat_poly_neg_val_Z
         rat_poly_copy_val_Z
         rat_poly_square_val_Z
         rat_poly_minus_one_val_Z
         rat_poly_zero_val_Z
         rat_poly_one_val_Z
         rat_poly_from_arrays_val_Z
         poly_from_array_val_Z].
    cbn [rpt_x rpt_y rhv_center rhv_real_scale rhv_imag_scale rhv_dir_x rhv_dir_y
         rpv_num rpv_den].
    repeat split; intro x;
      repeat first [rewrite Hone | rewrite Hzero | rewrite Hcopy | rewrite Hneg | rewrite Hsquare | rewrite Hmul | rewrite Hadd | rewrite Hsub];
      ring.
  - unfold rat_hyperbola_store_Z, rat_point_store_Z.
    unfold rat_hyperbola_missed_workspace_store_Z.
    unfold rat_hyperbola_missed_point_val_Z.
    unfold rat_hyperbola_missed_real_x_val_Z, rat_hyperbola_missed_real_y_val_Z.
    unfold rat_hyperbola_missed_out_x_val_Z, rat_hyperbola_missed_out_y_val_Z.
    change
      (rat_poly_store_Z &(out_pre # "rat_point" ->ₛ "x")
        (rat_poly_sub_val_Z
          (rpt_x (rhv_center ev))
          (rat_poly_mul_val_Z (rhv_real_scale ev) (rhv_dir_x ev))))
    with
      (rat_poly_store_Z &(out_pre # "rat_point" ->ₛ "x")
        (rat_poly_sub_val_Z
          (rpt_x (rhv_center ev))
          (rat_hyperbola_missed_real_x_val_Z ev))).
    change
      (rat_poly_store_Z &(out_pre # "rat_point" ->ₛ "y")
        (rat_poly_sub_val_Z
          (rpt_y (rhv_center ev))
          (rat_poly_mul_val_Z (rhv_real_scale ev) (rhv_dir_y ev))))
    with
      (rat_poly_store_Z &(out_pre # "rat_point" ->ₛ "y")
        (rat_poly_sub_val_Z
          (rpt_y (rhv_center ev))
          (rat_hyperbola_missed_real_y_val_Z ev))).
    simpl.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_hyperbola_missed_point_partial_solve_wit_1_pure : rat_hyperbola_missed_point_partial_solve_wit_1_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_missed_point_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_missed_point_partial_solve_wit_2_pure : rat_hyperbola_missed_point_partial_solve_wit_2_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_missed_point_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_missed_point_partial_solve_wit_3_pure : rat_hyperbola_missed_point_partial_solve_wit_3_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_missed_point_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_missed_point_partial_solve_wit_4_pure : rat_hyperbola_missed_point_partial_solve_wit_4_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_missed_point_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_entail_wit_1 : rat_hyperbola_conic_coeffs_entail_wit_1.
Proof.
  left.
  hnf; intros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    exact PreH15.
  - unfold rat_hyperbola_center_cross_x_val_Z,
           rat_hyperbola_center_cross_y_val_Z,
           rat_hyperbola_center_cross_val_Z,
           rat_hyperbola_center_dot_val_Z,
           rat_hyperbola_neg_center_dot_val_Z,
           rat_hyperbola_center_dot_x_val_Z,
           rat_hyperbola_center_dot_y_val_Z,
           rat_hyperbola_dir_norm_val_Z,
           rat_hyperbola_dir_norm2_val_Z,
           rat_hyperbola_dir_x2_val_Z,
           rat_hyperbola_dir_y2_val_Z,
           rat_hyperbola_dir_xy_val_Z,
           rat_hyperbola_imag2_val_Z,
           rat_hyperbola_real2_val_Z.
    derivable1_refl_tac.
Qed.
(*
Proof.
  left.
  hnf; intros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold rat_hyperbola_conic_coeffs_guard_Z in *.
    tauto.
  - assert (Hprefix :
        forall e_pre ws_pre ev (Frame : Assertion),
          (rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_x")
             (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_x (rhv_center ev)))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_y")
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_y (rhv_center ev)))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross")
                (rat_poly_sub_val_Z
                   (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_x (rhv_center ev)))
                   (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_y (rhv_center ev))))
           ** rat_poly_sub_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_center_cross")
                (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_x (rhv_center ev)))
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_y (rhv_center ev)))
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "dir_x") (rhv_dir_x ev)
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "center" .ₛ "y") (rpt_y (rhv_center ev))
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "dir_y") (rhv_dir_y ev)
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "center" .ₛ "x") (rpt_x (rhv_center ev))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot")
                (rat_poly_add_val_Z
                   (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
                   (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev))))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot")
                (rat_poly_neg_val_Z
                   (rat_poly_add_val_Z
                      (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
                      (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev)))))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x")
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y")
                (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev)))
           ** rat_poly_add_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot")
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
                (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev)))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm")
                (rat_poly_add_val_Z
                   (rat_poly_square_val_Z (rhv_dir_x ev))
                   (rat_poly_square_val_Z (rhv_dir_y ev)))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2")
                (rat_poly_square_val_Z
                   (rat_poly_add_val_Z
                      (rat_poly_square_val_Z (rhv_dir_x ev))
                      (rat_poly_square_val_Z (rhv_dir_y ev))))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2")
                (rat_poly_square_val_Z (rhv_dir_x ev))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2")
                (rat_poly_square_val_Z (rhv_dir_y ev))
           ** rat_poly_add_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm")
                (rat_poly_square_val_Z (rhv_dir_x ev))
                (rat_poly_square_val_Z (rhv_dir_y ev))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy")
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rhv_dir_y ev))
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "imag_scale") (rhv_imag_scale ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2")
                (rat_poly_square_val_Z (rhv_imag_scale ev))
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "real_scale") (rhv_real_scale ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2")
                (rat_poly_square_val_Z (rhv_real_scale ev))
           ** Frame)
          |--
          (rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_x")
             (rat_hyperbola_center_cross_x_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_y")
                (rat_hyperbola_center_cross_y_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross")
                (rat_hyperbola_center_cross_val_Z ev)
           ** rat_poly_sub_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_center_cross")
                (rat_hyperbola_center_cross_x_val_Z ev)
                (rat_hyperbola_center_cross_y_val_Z ev)
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "dir_x") (rhv_dir_x ev)
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "center" .ₛ "y") (rpt_y (rhv_center ev))
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "dir_y") (rhv_dir_y ev)
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "center" .ₛ "x") (rpt_x (rhv_center ev))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot")
                (rat_hyperbola_center_dot_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot")
                (rat_hyperbola_neg_center_dot_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x")
                (rat_hyperbola_center_dot_x_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y")
                (rat_hyperbola_center_dot_y_val_Z ev)
           ** rat_poly_add_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot")
                (rat_hyperbola_center_dot_x_val_Z ev)
                (rat_hyperbola_center_dot_y_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm")
                (rat_hyperbola_dir_norm_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2")
                (rat_hyperbola_dir_norm2_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2")
                (rat_hyperbola_dir_x2_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2")
                (rat_hyperbola_dir_y2_val_Z ev)
           ** rat_poly_add_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm")
                (rat_hyperbola_dir_x2_val_Z ev)
                (rat_hyperbola_dir_y2_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy")
                (rat_hyperbola_dir_xy_val_Z ev)
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "imag_scale") (rhv_imag_scale ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2")
                (rat_hyperbola_imag2_val_Z ev)
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "real_scale") (rhv_real_scale ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2")
                (rat_hyperbola_real2_val_Z ev)
           ** Frame)).
    {
      intros.
      assert (Hcc :
          forall Frame1 : Assertion,
          (rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_x")
             (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_x (rhv_center ev)))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_y")
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_y (rhv_center ev)))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross")
                (rat_poly_sub_val_Z
                   (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_x (rhv_center ev)))
                   (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_y (rhv_center ev))))
           ** rat_poly_sub_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_center_cross")
                (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_x (rhv_center ev)))
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_y (rhv_center ev)))
           ** Frame1)
          |--
          (rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_x")
             (rat_hyperbola_center_cross_x_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_y")
                (rat_hyperbola_center_cross_y_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross")
                (rat_hyperbola_center_cross_val_Z ev)
           ** rat_poly_sub_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_center_cross")
                (rat_hyperbola_center_cross_x_val_Z ev)
                (rat_hyperbola_center_cross_y_val_Z ev)
           ** Frame1)).
      {
        intros Frame1.
        unfold rat_poly_store_Z at 1 2 3 4 5 6.
        unfold rat_hyperbola_center_cross_x_val_Z,
               rat_hyperbola_center_cross_y_val_Z,
               rat_hyperbola_center_cross_val_Z.
        unfold rat_poly_sub_workspace_result_Z.
        unfold rat_poly_store_undef_Z, poly_store_undef_Z.
        simpl.
        Intros tmp3v.
        Exists tmp3v.
        sepcon_assoc_change.
        cancel.
      }
      assert (Hcd :
          forall Frame1 : Assertion,
          (rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot")
             (rat_poly_add_val_Z
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
                (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev))))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot")
                (rat_poly_neg_val_Z
                   (rat_poly_add_val_Z
                      (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
                      (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev)))))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x")
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y")
                (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev)))
           ** rat_poly_add_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot")
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
                (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev)))
           ** Frame1)
          |--
          (rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot")
             (rat_hyperbola_center_dot_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot")
                (rat_hyperbola_neg_center_dot_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x")
                (rat_hyperbola_center_dot_x_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y")
                (rat_hyperbola_center_dot_y_val_Z ev)
           ** rat_poly_add_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot")
                (rat_hyperbola_center_dot_x_val_Z ev)
                (rat_hyperbola_center_dot_y_val_Z ev)
           ** Frame1)).
      {
        intros Frame1.
        unfold rat_poly_store_Z at 1 2 3 4 5 6 7 8.
        unfold rat_hyperbola_center_dot_val_Z,
               rat_hyperbola_neg_center_dot_val_Z,
               rat_hyperbola_center_dot_x_val_Z,
               rat_hyperbola_center_dot_y_val_Z.
        unfold rat_poly_add_workspace_result_Z.
        unfold rat_poly_store_undef_Z, poly_store_undef_Z.
        simpl.
        Intros tmp3v.
        Exists tmp3v.
        sepcon_assoc_change.
        cancel.
      }
      assert (Hdn :
          forall Frame1 : Assertion,
          (rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm")
             (rat_poly_add_val_Z
                (rat_poly_square_val_Z (rhv_dir_x ev))
                (rat_poly_square_val_Z (rhv_dir_y ev)))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2")
                (rat_poly_square_val_Z
                   (rat_poly_add_val_Z
                      (rat_poly_square_val_Z (rhv_dir_x ev))
                      (rat_poly_square_val_Z (rhv_dir_y ev))))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2")
                (rat_poly_square_val_Z (rhv_dir_x ev))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2")
                (rat_poly_square_val_Z (rhv_dir_y ev))
           ** rat_poly_add_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm")
                (rat_poly_square_val_Z (rhv_dir_x ev))
                (rat_poly_square_val_Z (rhv_dir_y ev))
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy")
                (rat_poly_mul_val_Z (rhv_dir_x ev) (rhv_dir_y ev))
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "imag_scale") (rhv_imag_scale ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2")
                (rat_poly_square_val_Z (rhv_imag_scale ev))
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "real_scale") (rhv_real_scale ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2")
                (rat_poly_square_val_Z (rhv_real_scale ev))
           ** Frame1)
          |--
          (rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm")
             (rat_hyperbola_dir_norm_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2")
                (rat_hyperbola_dir_norm2_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2")
                (rat_hyperbola_dir_x2_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2")
                (rat_hyperbola_dir_y2_val_Z ev)
           ** rat_poly_add_workspace_result_Z
                &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm")
                (rat_hyperbola_dir_x2_val_Z ev)
                (rat_hyperbola_dir_y2_val_Z ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy")
                (rat_hyperbola_dir_xy_val_Z ev)
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "imag_scale") (rhv_imag_scale ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2")
                (rat_hyperbola_imag2_val_Z ev)
           ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "real_scale") (rhv_real_scale ev)
           ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2")
                (rat_hyperbola_real2_val_Z ev)
           ** Frame1)).
      {
        intros Frame1.
        unfold rat_poly_store_Z at 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18.
        unfold rat_hyperbola_dir_norm_val_Z,
               rat_hyperbola_dir_norm2_val_Z,
               rat_hyperbola_dir_x2_val_Z,
               rat_hyperbola_dir_y2_val_Z,
               rat_hyperbola_dir_xy_val_Z,
               rat_hyperbola_imag2_val_Z,
               rat_hyperbola_real2_val_Z.
        unfold rat_poly_add_workspace_result_Z.
        unfold rat_poly_store_undef_Z, poly_store_undef_Z.
        simpl.
        Intros tmp3v.
        Exists tmp3v.
        sepcon_assoc_change.
        cancel.
      }
      sep_apply (Hcc
        (rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "dir_x") (rhv_dir_x ev)
         ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "center" .ₛ "y") (rpt_y (rhv_center ev))
         ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "dir_y") (rhv_dir_y ev)
         ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "center" .ₛ "x") (rpt_x (rhv_center ev))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot")
              (rat_poly_add_val_Z
                 (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
                 (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev))))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot")
              (rat_poly_neg_val_Z
                 (rat_poly_add_val_Z
                    (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
                    (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev)))))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x")
              (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y")
              (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev)))
         ** rat_poly_add_workspace_result_Z
              &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot")
              (rat_poly_mul_val_Z (rhv_dir_x ev) (rpt_x (rhv_center ev)))
              (rat_poly_mul_val_Z (rhv_dir_y ev) (rpt_y (rhv_center ev)))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm")
              (rat_poly_add_val_Z
                 (rat_poly_square_val_Z (rhv_dir_x ev))
                 (rat_poly_square_val_Z (rhv_dir_y ev)))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2")
              (rat_poly_square_val_Z
                 (rat_poly_add_val_Z
                    (rat_poly_square_val_Z (rhv_dir_x ev))
                    (rat_poly_square_val_Z (rhv_dir_y ev))))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2")
              (rat_poly_square_val_Z (rhv_dir_x ev))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2")
              (rat_poly_square_val_Z (rhv_dir_y ev))
         ** rat_poly_add_workspace_result_Z
              &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm")
              (rat_poly_square_val_Z (rhv_dir_x ev))
              (rat_poly_square_val_Z (rhv_dir_y ev))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy")
              (rat_poly_mul_val_Z (rhv_dir_x ev) (rhv_dir_y ev))
         ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "imag_scale") (rhv_imag_scale ev)
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2")
              (rat_poly_square_val_Z (rhv_imag_scale ev))
         ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "real_scale") (rhv_real_scale ev)
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2")
              (rat_poly_square_val_Z (rhv_real_scale ev))
         ** Frame)).
      sep_apply (Hcd
        (rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm")
              (rat_poly_add_val_Z
                 (rat_poly_square_val_Z (rhv_dir_x ev))
                 (rat_poly_square_val_Z (rhv_dir_y ev)))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2")
              (rat_poly_square_val_Z
                 (rat_poly_add_val_Z
                    (rat_poly_square_val_Z (rhv_dir_x ev))
                    (rat_poly_square_val_Z (rhv_dir_y ev))))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2")
              (rat_poly_square_val_Z (rhv_dir_x ev))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2")
              (rat_poly_square_val_Z (rhv_dir_y ev))
         ** rat_poly_add_workspace_result_Z
              &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm")
              (rat_poly_square_val_Z (rhv_dir_x ev))
              (rat_poly_square_val_Z (rhv_dir_y ev))
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy")
              (rat_poly_mul_val_Z (rhv_dir_x ev) (rhv_dir_y ev))
         ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "imag_scale") (rhv_imag_scale ev)
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2")
              (rat_poly_square_val_Z (rhv_imag_scale ev))
         ** rat_poly_store_Z &((e_pre) # "rat_hyperbola" ->ₛ "real_scale") (rhv_real_scale ev)
         ** rat_poly_store_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2")
              (rat_poly_square_val_Z (rhv_real_scale ev))
         ** Frame)).
      sep_apply (Hdn Frame).
      sepcon_assoc_change.
      cancel.
    }
    sep_apply (Hprefix e_pre ws_pre ev
      (rat_poly_workspace_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_raw_f")
       ** rat_poly_workspace_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_f_left")
       ** rat_poly_workspace_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_e")
       ** rat_poly_workspace_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_d_right_two")
       ** rat_poly_workspace_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_c")
       ** rat_poly_workspace_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_raw_b_base")
       ** rat_poly_workspace_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_a")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_tail")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_scale")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left2")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left1")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_core")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_seed")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_core")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_seed")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_core")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_seed")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_core")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_seed")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_right")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_left")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp4")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp3")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp2")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp1")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross2")
       ** rat_poly_store_undef_Z &((ws_pre) # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot2")
       ** rat_poly_store_Z two_pre twov
       ** rat_conic_store_undef_Z out_pre)).
    sepcon_assoc_change.
    cancel.
Qed.
*)

Lemma proof_of_rat_hyperbola_conic_coeffs_entail_wit_3 : rat_hyperbola_conic_coeffs_entail_wit_3.
Proof.
  left.
  hnf; intros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    exact PreH4.
  - derivable1_refl_tac.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_return_wit_1 : rat_hyperbola_conic_coeffs_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_hyperbola_conic_coeffs_val_Z ev twov).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_hyperbola_conic_coeffs_spec_R_refl.
  - unfold rat_hyperbola_conic_coeffs_result_Z,
           rat_hyperbola_conic_coeffs_val_Z,
           rat_hyperbola_raw_A_val_Z,
           rat_hyperbola_raw_B_val_Z,
           rat_hyperbola_raw_C_val_Z,
           rat_hyperbola_raw_D_val_Z,
           rat_hyperbola_raw_E_val_Z,
           rat_hyperbola_raw_F_val_Z,
           rat_hyperbola_raw_a_left_val_Z,
           rat_hyperbola_raw_a_right_val_Z,
           rat_hyperbola_raw_b_base_val_Z,
           rat_hyperbola_raw_b_scaled_val_Z,
           rat_hyperbola_raw_c_left_val_Z,
           rat_hyperbola_raw_c_right_val_Z,
           rat_hyperbola_raw_d_left_seed_val_Z,
           rat_hyperbola_raw_d_left_core_val_Z,
           rat_hyperbola_raw_d_right_seed_val_Z,
           rat_hyperbola_raw_d_right_core_val_Z,
           rat_hyperbola_raw_d_left_val_Z,
           rat_hyperbola_raw_e_left_seed_val_Z,
           rat_hyperbola_raw_e_left_core_val_Z,
           rat_hyperbola_raw_e_right_seed_val_Z,
           rat_hyperbola_raw_e_right_core_val_Z,
           rat_hyperbola_raw_e_left_val_Z,
           rat_hyperbola_raw_f_left1_val_Z,
           rat_hyperbola_raw_f_left2_val_Z,
           rat_hyperbola_raw_f_left_val_Z,
           rat_hyperbola_raw_f_scale_val_Z,
           rat_hyperbola_raw_f_tail_val_Z.
    simpl.
    derivable1_refl_tac.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_1_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_1_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_2_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_2_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_3_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_3_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_4_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_4_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_5_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_5_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_6_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_6_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_7_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_7_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_8_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_8_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_9_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_9_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_10_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_10_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_11_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_11_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_12_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_12_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_13_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_13_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_14_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_14_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_15_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_15_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_16_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_16_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_17_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_17_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_18_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_18_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_19_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_19_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_20_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_20_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_21_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_21_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_22_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_22_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_23_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_23_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_24_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_24_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_25_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_25_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_26_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_26_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_27_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_27_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_28_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_28_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_29_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_29_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_30_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_30_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_31_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_31_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_32_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_32_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_33_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_33_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_34_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_34_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_35_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_35_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_36_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_36_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_37_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_37_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_38_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_38_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_39_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_39_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_40_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_40_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_41_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_41_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_42_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_42_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.

Lemma proof_of_rat_hyperbola_conic_coeffs_partial_solve_wit_43_pure : rat_hyperbola_conic_coeffs_partial_solve_wit_43_pure.
Proof.
  right.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  unfold rat_hyperbola_conic_coeffs_guard_Z in *.
  tauto.
Qed.
