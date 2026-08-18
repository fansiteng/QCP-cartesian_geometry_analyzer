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
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_line_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_line_proof_auto.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_core_abs_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Logic.SeparationLogic.ProofTheory.DerivedRules.
Require Import Logic.SeparationLogic.ProofTheory.SeparationLogic.
Require Import Logic.PropositionalLogic.ProofTheory.Intuitionistic.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_line_abs_lib.
Local Open Scope sac.

Lemma proof_of_rat_point_from_coords_return_wit_1 : rat_point_from_coords_return_wit_1.
Proof.
  right.
  hnf; intros.
  sepcon_assoc_change.
  repeat cancel.
  Exists (rat_point_from_coords_val_Z xv yv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_point_from_coords_val_Z_spec.
  - unfold rat_point_from_coords_val_Z.
    cbn [rpt_x rpt_y].
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_line_from_coeffs_return_wit_1 : rat_line_from_coeffs_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_line_from_coeffs_val_Z Av Bv Cv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_line_from_coeffs_val_Z_spec.
  - unfold rat_line_from_coeffs_val_Z, rat_line_store_Z.
    cbn [rlv_A rlv_B rlv_C].
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_line_from_points_entail_wit_1_split_goal_spatial : rat_line_from_points_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_from_points_before_C_frame_Z, rat_point_store_Z.
  unfold rat_line_from_points_A_val_Z, rat_line_from_points_B_val_Z.
  cbv [rat_line_from_points_c_left_val_Z
       rat_line_from_points_c_right_val_Z].
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_line_from_points_entail_wit_1 : rat_line_from_points_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_from_points_entail_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_from_points_return_wit_1 : rat_line_from_points_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_line_from_points_val_Z p1v p2v).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_line_from_points_val_Z_spec.
    exact PreH2.
  - unfold rat_line_from_points_workspace_store_Z, rat_line_from_points_workspace_result_Z.
    unfold rat_point_store_Z.
    unfold rat_line_from_points_val_Z.
    unfold rat_line_from_points_A_val_Z, rat_line_from_points_B_val_Z.
    unfold rat_line_from_points_C_val_Z.
    cbv [rat_line_from_points_c_left_val_Z
         rat_line_from_points_c_right_val_Z].
    cbn [rlv_A rlv_B rlv_C].
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_line_from_point_slope_raw_entail_wit_1_split_goal_spatial : rat_line_from_point_slope_raw_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_point_slope_raw_before_C_frame_Z, rat_point_store_Z.
  unfold rat_line_point_slope_raw_kx_val_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_line_from_point_slope_raw_entail_wit_1 : rat_line_from_point_slope_raw_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_from_point_slope_raw_entail_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_from_point_slope_raw_return_wit_1 : rat_line_from_point_slope_raw_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_line_point_slope_raw_val_Z pv slopev minus_onev).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_line_point_slope_raw_val_Z_spec.
    exact PreH2.
  - unfold rat_point_store_Z.
    unfold rat_line_point_slope_raw_workspace_store_Z.
    unfold rat_line_point_slope_raw_val_Z, rat_line_point_slope_raw_kx_val_Z.
    unfold rat_line_point_slope_raw_C_val_Z.
    cbn [rlv_A rlv_B rlv_C].
    change (rat_line_point_slope_raw_kx_val_Z pv slopev)
      with (rat_poly_mul_val_Z slopev (rpt_x pv)).
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_line_from_point_slope_entail_wit_1 : rat_line_from_point_slope_entail_wit_1.
Proof.
  right.
  hnf; intros.
  Exists rv_2.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    eapply rat_line_point_slope_spec_from_raw_spec.
    exact PreH1.
  - sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_1_split_goal_spatial : rat_line_intersection_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_intersection_before_det_frame_Z, rat_line_store_Z.
  unfold rat_line_intersection_det_left_val_Z, rat_line_intersection_det_right_val_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_1 : rat_line_intersection_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_intersection_entail_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_2_split_goal_spatial : rat_line_intersection_entail_wit_2_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_intersection_before_x_num_frame_Z, rat_line_store_Z.
  unfold rat_line_intersection_det_val_Z.
  unfold rat_line_intersection_det_left_val_Z, rat_line_intersection_det_right_val_Z.
  unfold rat_line_intersection_x_left_val_Z, rat_line_intersection_x_right_val_Z.
  sep_apply rat_poly_sub_workspace_result_to_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_2 : rat_line_intersection_entail_wit_2.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_intersection_entail_wit_2_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_3_split_goal_spatial : rat_line_intersection_entail_wit_3_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_intersection_before_x_div_frame_Z, rat_line_store_Z.
  unfold rat_line_intersection_det_val_Z.
  unfold rat_line_intersection_det_left_val_Z, rat_line_intersection_det_right_val_Z.
  unfold rat_line_intersection_x_left_val_Z, rat_line_intersection_x_right_val_Z.
  unfold rat_line_intersection_x_num_val_Z.
  unfold rat_line_intersection_x_left_val_Z, rat_line_intersection_x_right_val_Z.
  sep_apply rat_poly_sub_workspace_result_to_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_3 : rat_line_intersection_entail_wit_3.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_intersection_entail_wit_3_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_4_split_goal_spatial : rat_line_intersection_entail_wit_4_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_intersection_before_y_num_frame_Z, rat_line_store_Z.
  unfold rat_line_intersection_det_val_Z.
  unfold rat_line_intersection_det_left_val_Z, rat_line_intersection_det_right_val_Z.
  unfold rat_line_intersection_x_left_val_Z, rat_line_intersection_x_right_val_Z.
  unfold rat_line_intersection_y_left_val_Z, rat_line_intersection_y_right_val_Z.
  unfold rat_line_intersection_x_num_val_Z, rat_line_intersection_val_Z.
  unfold rat_line_intersection_det_val_Z, rat_line_intersection_x_num_val_Z.
  unfold rat_line_intersection_det_left_val_Z, rat_line_intersection_det_right_val_Z.
  unfold rat_line_intersection_x_left_val_Z, rat_line_intersection_x_right_val_Z.
  cbn [rpt_x].
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_4 : rat_line_intersection_entail_wit_4.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_intersection_entail_wit_4_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_5_split_goal_spatial : rat_line_intersection_entail_wit_5_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_intersection_before_y_div_frame_Z, rat_line_store_Z.
  unfold rat_line_intersection_det_val_Z.
  unfold rat_line_intersection_det_left_val_Z, rat_line_intersection_det_right_val_Z.
  unfold rat_line_intersection_x_left_val_Z, rat_line_intersection_x_right_val_Z.
  unfold rat_line_intersection_y_left_val_Z, rat_line_intersection_y_right_val_Z.
  unfold rat_line_intersection_x_num_val_Z, rat_line_intersection_y_num_val_Z.
  unfold rat_line_intersection_val_Z.
  unfold rat_line_intersection_det_val_Z.
  unfold rat_line_intersection_x_num_val_Z, rat_line_intersection_y_num_val_Z.
  unfold rat_line_intersection_det_left_val_Z, rat_line_intersection_det_right_val_Z.
  unfold rat_line_intersection_x_left_val_Z, rat_line_intersection_x_right_val_Z.
  unfold rat_line_intersection_y_left_val_Z, rat_line_intersection_y_right_val_Z.
  cbn [rpt_x].
  sep_apply rat_poly_sub_workspace_result_to_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_line_intersection_entail_wit_5 : rat_line_intersection_entail_wit_5.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_intersection_entail_wit_5_split_goal_spatial; auto.
Qed.
Lemma proof_of_rat_line_intersection_return_wit_1 : rat_line_intersection_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_line_intersection_val_Z l1v l2v).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_line_intersection_val_Z_spec.
    exact PreH2.
  - unfold rat_point_store_Z,
           rat_line_intersection_workspace_store_Z,
           rat_line_intersection_val_Z.
    cbn [rpt_x rpt_y].
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_rat_point_distance2_entail_wit_1_split_goal_spatial : rat_point_distance2_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_point_store_Z,
         rat_point_distance2_dx_val_Z,
         rat_point_distance2_dy_val_Z,
         rat_point_distance2_dx2_val_Z,
         rat_point_distance2_dy2_val_Z.
  sep_apply rat_poly_sub_workspace_result_to_undef_Z.
  sep_apply rat_poly_sub_workspace_result_to_undef_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_point_distance2_entail_wit_1 : rat_point_distance2_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_point_distance2_entail_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_point_distance2_entail_wit_2_split_goal_spatial : rat_point_distance2_entail_wit_2_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_point_store_Z,
         rat_point_distance2_dx_val_Z,
         rat_point_distance2_dy_val_Z,
         rat_point_distance2_dx2_val_Z,
         rat_point_distance2_dy2_val_Z.
  sepcon_assoc_change.
  repeat cancel.
  apply derivable1_sepcon_comm.
Qed.

Lemma proof_of_rat_point_distance2_entail_wit_2 : rat_point_distance2_entail_wit_2.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_point_distance2_entail_wit_2_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_point_distance2_return_wit_1 : rat_point_distance2_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_point_distance2_val_Z p1v p2v).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_point_distance2_val_Z_spec; exact PreH2.
  - unfold rat_point_store_Z,
           rat_point_distance2_val_Z,
           rat_point_distance2_dx_val_Z,
           rat_point_distance2_dy_val_Z,
           rat_point_distance2_dx2_val_Z,
           rat_point_distance2_dy2_val_Z.
    sep_apply rat_poly_add_workspace_result_to_undef_Z.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_1_split_goal_spatial : rat_point_line_distance2_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_point_line_distance2_ax_val_Z,
         rat_point_line_distance2_by_val_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_1 : rat_point_line_distance2_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_point_line_distance2_entail_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_2_split_goal_spatial : rat_point_line_distance2_entail_wit_2_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_point_store_Z, rat_line_store_Z.
  cbv [rat_point_line_distance2_eval_sum_val_Z].
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_2 : rat_point_line_distance2_entail_wit_2.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_point_line_distance2_entail_wit_2_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_3_split_goal_spatial : rat_point_line_distance2_entail_wit_3_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_point_line_distance2_eval_val_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_3 : rat_point_line_distance2_entail_wit_3.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_point_line_distance2_entail_wit_3_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_4_split_goal_spatial : rat_point_line_distance2_entail_wit_4_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_point_line_distance2_eval2_val_Z,
         rat_line_norm2_A2_val_Z,
         rat_line_norm2_B2_val_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_4 : rat_point_line_distance2_entail_wit_4.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_point_line_distance2_entail_wit_4_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_5_split_goal_spatial : rat_point_line_distance2_entail_wit_5_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_line_norm2_val_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_point_line_distance2_entail_wit_5 : rat_point_line_distance2_entail_wit_5.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_point_line_distance2_entail_wit_5_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_point_line_distance2_return_wit_1 : rat_point_line_distance2_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_point_line_distance2_val_Z pv lv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_point_line_distance2_val_Z_spec; exact PreH2.
  - unfold rat_point_store_Z, rat_line_store_Z,
           rat_point_line_distance2_workspace_store_Z,
           rat_point_line_distance2_val_Z.
    unfold rat_point_line_distance2_eval2_val_Z,
           rat_line_norm2_val_Z.
    unfold rat_point_line_distance2_ax_val_Z,
           rat_point_line_distance2_by_val_Z,
           rat_point_line_distance2_eval_val_Z,
           rat_line_norm2_A2_val_Z,
           rat_line_norm2_B2_val_Z.
    cbv [rat_point_line_distance2_eval_sum_val_Z].
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_1_split_goal_spatial : rat_parallel_line_distance2_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_store_Z.
  unfold rat_parallel_line_distance2_c1a2_val_Z,
         rat_parallel_line_distance2_c2a1_val_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_1 : rat_parallel_line_distance2_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_parallel_line_distance2_entail_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_2_split_goal_spatial : rat_parallel_line_distance2_entail_wit_2_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_store_Z.
  unfold rat_parallel_line_distance2_c1a2_val_Z,
         rat_parallel_line_distance2_c2a1_val_Z,
         rat_parallel_line_distance2_u_val_Z,
         rat_parallel_line_distance2_c1b2_val_Z,
         rat_parallel_line_distance2_c2b1_val_Z,
         rat_parallel_line_distance2_v_val_Z,
         rat_parallel_line_distance2_u2_val_Z,
         rat_parallel_line_distance2_v2_val_Z,
         rat_parallel_line_distance2_numerator_val_Z,
         rat_parallel_line_distance2_A1_2_val_Z,
         rat_parallel_line_distance2_B1_2_val_Z,
         rat_parallel_line_distance2_norm1_val_Z,
         rat_parallel_line_distance2_A2_2_val_Z,
         rat_parallel_line_distance2_B2_2_val_Z,
         rat_parallel_line_distance2_norm2_val_Z,
         rat_parallel_line_distance2_denominator_val_Z.
  change
    (rat_poly_sub_val_Z
       (rat_poly_mul_val_Z (rlv_C l1v) (rlv_A l2v))
       (rat_poly_mul_val_Z (rlv_C l2v) (rlv_A l1v)))
    with (rat_poly_sub_val_Z
            (rat_parallel_line_distance2_c1a2_val_Z l1v l2v)
            (rat_parallel_line_distance2_c2a1_val_Z l1v l2v)).
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_2 : rat_parallel_line_distance2_entail_wit_2.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_parallel_line_distance2_entail_wit_2_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_3_split_goal_spatial : rat_parallel_line_distance2_entail_wit_3_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_store_Z.
  unfold rat_parallel_line_distance2_c1a2_val_Z,
         rat_parallel_line_distance2_c2a1_val_Z,
         rat_parallel_line_distance2_u_val_Z,
         rat_parallel_line_distance2_c1b2_val_Z,
         rat_parallel_line_distance2_c2b1_val_Z,
         rat_parallel_line_distance2_v_val_Z,
         rat_parallel_line_distance2_u2_val_Z,
         rat_parallel_line_distance2_v2_val_Z,
         rat_parallel_line_distance2_numerator_val_Z,
         rat_parallel_line_distance2_A1_2_val_Z,
         rat_parallel_line_distance2_B1_2_val_Z,
         rat_parallel_line_distance2_norm1_val_Z,
         rat_parallel_line_distance2_A2_2_val_Z,
         rat_parallel_line_distance2_B2_2_val_Z,
         rat_parallel_line_distance2_norm2_val_Z,
         rat_parallel_line_distance2_denominator_val_Z.
  change
    (rat_poly_sub_val_Z
       (rat_poly_mul_val_Z (rlv_C l1v) (rlv_B l2v))
       (rat_poly_mul_val_Z (rlv_C l2v) (rlv_B l1v)))
    with (rat_poly_sub_val_Z
            (rat_parallel_line_distance2_c1b2_val_Z l1v l2v)
            (rat_parallel_line_distance2_c2b1_val_Z l1v l2v)).
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_3 : rat_parallel_line_distance2_entail_wit_3.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_parallel_line_distance2_entail_wit_3_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_4_split_goal_spatial : rat_parallel_line_distance2_entail_wit_4_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_store_Z.
  unfold rat_parallel_line_distance2_c1a2_val_Z,
         rat_parallel_line_distance2_c2a1_val_Z,
         rat_parallel_line_distance2_u_val_Z,
         rat_parallel_line_distance2_c1b2_val_Z,
         rat_parallel_line_distance2_c2b1_val_Z,
         rat_parallel_line_distance2_v_val_Z,
         rat_parallel_line_distance2_u2_val_Z,
         rat_parallel_line_distance2_v2_val_Z,
         rat_parallel_line_distance2_numerator_val_Z,
         rat_parallel_line_distance2_A1_2_val_Z,
         rat_parallel_line_distance2_B1_2_val_Z,
         rat_parallel_line_distance2_norm1_val_Z,
         rat_parallel_line_distance2_A2_2_val_Z,
         rat_parallel_line_distance2_B2_2_val_Z,
         rat_parallel_line_distance2_norm2_val_Z,
         rat_parallel_line_distance2_denominator_val_Z.
  change
    (rat_poly_square_val_Z
       (rat_poly_sub_val_Z
          (rat_parallel_line_distance2_c1a2_val_Z l1v l2v)
          (rat_parallel_line_distance2_c2a1_val_Z l1v l2v)))
    with (rat_poly_square_val_Z
            (rat_parallel_line_distance2_u_val_Z l1v l2v)).
  change
    (rat_poly_square_val_Z
       (rat_poly_sub_val_Z
          (rat_parallel_line_distance2_c1b2_val_Z l1v l2v)
          (rat_parallel_line_distance2_c2b1_val_Z l1v l2v)))
    with (rat_poly_square_val_Z
            (rat_parallel_line_distance2_v_val_Z l1v l2v)).
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_4 : rat_parallel_line_distance2_entail_wit_4.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_parallel_line_distance2_entail_wit_4_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_5_split_goal_spatial : rat_parallel_line_distance2_entail_wit_5_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_store_Z.
  unfold rat_parallel_line_distance2_c1a2_val_Z,
         rat_parallel_line_distance2_c2a1_val_Z,
         rat_parallel_line_distance2_u_val_Z,
         rat_parallel_line_distance2_c1b2_val_Z,
         rat_parallel_line_distance2_c2b1_val_Z,
         rat_parallel_line_distance2_v_val_Z,
         rat_parallel_line_distance2_u2_val_Z,
         rat_parallel_line_distance2_v2_val_Z,
         rat_parallel_line_distance2_numerator_val_Z,
         rat_parallel_line_distance2_A1_2_val_Z,
         rat_parallel_line_distance2_B1_2_val_Z,
         rat_parallel_line_distance2_norm1_val_Z,
         rat_parallel_line_distance2_A2_2_val_Z,
         rat_parallel_line_distance2_B2_2_val_Z,
         rat_parallel_line_distance2_norm2_val_Z,
         rat_parallel_line_distance2_denominator_val_Z.
  change
    (rat_poly_add_val_Z
       (rat_poly_square_val_Z (rat_parallel_line_distance2_u_val_Z l1v l2v))
       (rat_poly_square_val_Z (rat_parallel_line_distance2_v_val_Z l1v l2v)))
    with (rat_poly_add_val_Z
            (rat_parallel_line_distance2_u2_val_Z l1v l2v)
            (rat_parallel_line_distance2_v2_val_Z l1v l2v)).
  change
    (rat_poly_add_val_Z
       (rat_poly_square_val_Z (rlv_A l1v))
       (rat_poly_square_val_Z (rlv_B l1v)))
    with (rat_poly_add_val_Z
            (rat_parallel_line_distance2_A1_2_val_Z l1v l2v)
            (rat_parallel_line_distance2_B1_2_val_Z l1v l2v)).
  change
    (rat_poly_add_val_Z
       (rat_poly_square_val_Z (rlv_A l2v))
       (rat_poly_square_val_Z (rlv_B l2v)))
    with (rat_poly_add_val_Z
            (rat_parallel_line_distance2_A2_2_val_Z l1v l2v)
            (rat_parallel_line_distance2_B2_2_val_Z l1v l2v)).
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_5 : rat_parallel_line_distance2_entail_wit_5.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_parallel_line_distance2_entail_wit_5_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_6_split_goal_spatial : rat_parallel_line_distance2_entail_wit_6_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_store_Z.
  unfold rat_parallel_line_distance2_c1a2_val_Z,
         rat_parallel_line_distance2_c2a1_val_Z,
         rat_parallel_line_distance2_u_val_Z,
         rat_parallel_line_distance2_c1b2_val_Z,
         rat_parallel_line_distance2_c2b1_val_Z,
         rat_parallel_line_distance2_v_val_Z,
         rat_parallel_line_distance2_u2_val_Z,
         rat_parallel_line_distance2_v2_val_Z,
         rat_parallel_line_distance2_numerator_val_Z,
         rat_parallel_line_distance2_A1_2_val_Z,
         rat_parallel_line_distance2_B1_2_val_Z,
         rat_parallel_line_distance2_norm1_val_Z,
         rat_parallel_line_distance2_A2_2_val_Z,
         rat_parallel_line_distance2_B2_2_val_Z,
         rat_parallel_line_distance2_norm2_val_Z,
         rat_parallel_line_distance2_denominator_val_Z.
  change
    (rat_poly_mul_val_Z
       (rat_poly_add_val_Z
          (rat_parallel_line_distance2_A1_2_val_Z l1v l2v)
          (rat_parallel_line_distance2_B1_2_val_Z l1v l2v))
       (rat_poly_add_val_Z
          (rat_parallel_line_distance2_A2_2_val_Z l1v l2v)
          (rat_parallel_line_distance2_B2_2_val_Z l1v l2v)))
    with (rat_poly_mul_val_Z
            (rat_parallel_line_distance2_norm1_val_Z l1v l2v)
            (rat_parallel_line_distance2_norm2_val_Z l1v l2v)).
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_parallel_line_distance2_entail_wit_6 : rat_parallel_line_distance2_entail_wit_6.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_parallel_line_distance2_entail_wit_6_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_parallel_line_distance2_return_wit_1_split_goal_1 : rat_parallel_line_distance2_return_wit_1_split_goal_1.
Proof.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  apply rat_parallel_line_distance2_val_Z_spec; exact PreH2.
Qed.

Lemma proof_of_rat_parallel_line_distance2_return_wit_1_split_goal_spatial : rat_parallel_line_distance2_return_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_parallel_line_distance2_workspace_store_Z,
         rat_parallel_line_distance2_val_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_parallel_line_distance2_return_wit_1 : rat_parallel_line_distance2_return_wit_1.
Proof.
  right; hnf; intros.
  apply _derivable1_andp_intros.
  - apply proof_of_rat_parallel_line_distance2_return_wit_1_split_goal_1; auto.
  - apply proof_of_rat_parallel_line_distance2_return_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_lines_parallel_entail_wit_1_split_goal_spatial : rat_lines_parallel_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_lines_parallel_before_eq_frame_Z, rat_line_store_Z.
  cbv [rat_lines_parallel_left_val_Z
       rat_lines_parallel_right_val_Z].
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_lines_parallel_entail_wit_1 : rat_lines_parallel_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_lines_parallel_entail_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_lines_parallel_return_wit_1_split_goal_1 : rat_lines_parallel_return_wit_1_split_goal_1.
Proof.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  destruct PreH2 as (Hleft & Hright & _).
  eapply rat_lines_parallel_val_Z_spec.
  - exact PreH1.
  - apply rat_poly_mul_val_Z_spec; exact Hleft.
  - apply rat_poly_mul_val_Z_spec; exact Hright.
Qed.

Lemma proof_of_rat_lines_parallel_return_wit_1_split_goal_spatial : rat_lines_parallel_return_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_lines_parallel_return_wit_1 : rat_lines_parallel_return_wit_1.
Proof.
  right.
  hnf; intros.
  apply _derivable1_andp_intros.
  - exact (proof_of_rat_lines_parallel_return_wit_1_split_goal_1
      l2_pre l1_pre ws_pre l2v l1v retval PreH1 PreH2).
  - exact (proof_of_rat_lines_parallel_return_wit_1_split_goal_spatial
      l2_pre l1_pre ws_pre l2v l1v retval PreH1 PreH2).
Qed.

Lemma proof_of_rat_lines_perpendicular_entail_wit_1_split_goal_spatial : rat_lines_perpendicular_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_lines_perpendicular_before_sum_frame_Z, rat_line_store_Z.
  cbv [rat_lines_perpendicular_left_val_Z
       rat_lines_perpendicular_right_val_Z].
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_lines_perpendicular_entail_wit_1 : rat_lines_perpendicular_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_lines_perpendicular_entail_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_lines_perpendicular_return_wit_1_split_goal_1 : rat_lines_perpendicular_return_wit_1_split_goal_1.
Proof.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  destruct PreH3 as (Hleft & Hright & _).
  eapply rat_lines_perpendicular_val_Z_spec.
  - exact PreH1.
  - apply rat_poly_mul_val_Z_spec; exact Hleft.
  - apply rat_poly_mul_val_Z_spec; exact Hright.
  - exact PreH2.
Qed.

Lemma proof_of_rat_lines_perpendicular_return_wit_1_split_goal_spatial : rat_lines_perpendicular_return_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  cbv [rat_lines_perpendicular_sum_val_Z
       rat_lines_perpendicular_left_val_Z
       rat_lines_perpendicular_right_val_Z].
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_lines_perpendicular_return_wit_1 : rat_lines_perpendicular_return_wit_1.
Proof.
  right.
  hnf; intros.
  apply _derivable1_andp_intros.
  - exact (proof_of_rat_lines_perpendicular_return_wit_1_split_goal_1
      l2_pre l1_pre ws_pre l2v l1v retval PreH1 PreH2 PreH3).
  - exact (proof_of_rat_lines_perpendicular_return_wit_1_split_goal_spatial
      l2_pre l1_pre ws_pre l2v l1v retval PreH1 PreH2 PreH3).
Qed.

Lemma proof_of_rat_line_through_point_parallel_entail_wit_1_split_goal_spatial : rat_line_through_point_parallel_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_through_point_parallel_before_sum_frame_Z.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_line_through_point_parallel_ax_val_Z.
  unfold rat_line_through_point_parallel_by_val_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_line_through_point_parallel_entail_wit_1 : rat_line_through_point_parallel_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_through_point_parallel_entail_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_through_point_parallel_entail_wit_2_split_goal_spatial : rat_line_through_point_parallel_entail_wit_2_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_through_point_parallel_before_C_frame_Z.
  unfold rat_line_through_point_parallel_output_Z.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_line_through_point_parallel_ax_val_Z.
  unfold rat_line_through_point_parallel_by_val_Z.
  cbv [rat_line_through_point_parallel_sum_val_Z].
  sepcon_assoc_change.
    change (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum")
      (rat_poly_add_val_Z
        (rat_line_through_point_parallel_ax_val_Z pv lv)
        (rat_line_through_point_parallel_by_val_Z pv lv)))
    with (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum")
      (rat_poly_add_val_Z
        (rat_poly_mul_val_Z (rlv_A lv) (rpt_x pv))
        (rat_poly_mul_val_Z (rlv_B lv) (rpt_y pv)))).
    repeat cancel.
Qed.

Lemma proof_of_rat_line_through_point_parallel_entail_wit_2 : rat_line_through_point_parallel_entail_wit_2.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_through_point_parallel_entail_wit_2_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_through_point_parallel_entail_wit_3_split_goal_spatial : rat_line_through_point_parallel_entail_wit_3_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_through_point_parallel_before_line_frame_Z.
  unfold rat_line_through_point_parallel_output_Z.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_line_through_point_parallel_C_val_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_line_through_point_parallel_entail_wit_3 : rat_line_through_point_parallel_entail_wit_3.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_through_point_parallel_entail_wit_3_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_through_point_parallel_return_wit_1_split_goal_1 : rat_line_through_point_parallel_return_wit_1_split_goal_1.
Proof.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  eapply rat_line_through_point_parallel_val_Z_spec.
  exact PreH2.
Qed.

Lemma proof_of_rat_line_through_point_parallel_return_wit_1_split_goal_spatial : rat_line_through_point_parallel_return_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_from_coeffs_spec_Z in PreH1.
  subst rv.
  unfold rat_line_through_point_parallel_workspace_store_Z.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_line_through_point_parallel_val_Z.
  unfold rat_line_from_coeffs_val_Z.
  cbn [rlv_A rlv_B rlv_C].
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_line_through_point_parallel_return_wit_1 : rat_line_through_point_parallel_return_wit_1.
Proof.
  right.
  hnf; intros.
  apply _derivable1_andp_intros.
  - apply proof_of_rat_line_through_point_parallel_return_wit_1_split_goal_1; auto.
  - apply proof_of_rat_line_through_point_parallel_return_wit_1_split_goal_spatial; auto.
Qed.

Lemma proof_of_rat_line_through_point_perpendicular_entail_wit_1_split_goal_spatial : rat_line_through_point_perpendicular_entail_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_through_point_perpendicular_before_C_frame_Z.
  unfold rat_line_through_point_perpendicular_output_Z.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_line_through_point_perpendicular_negA_val_Z.
  unfold rat_line_through_point_perpendicular_Ay_val_Z.
  unfold rat_line_through_point_perpendicular_Bx_val_Z.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma proof_of_rat_line_through_point_perpendicular_entail_wit_1 : rat_line_through_point_perpendicular_entail_wit_1.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_through_point_perpendicular_entail_wit_1_split_goal_spatial; auto.
Qed. 

Lemma proof_of_rat_line_through_point_perpendicular_entail_wit_2_split_goal_spatial : rat_line_through_point_perpendicular_entail_wit_2_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_through_point_perpendicular_before_line_frame_Z.
  unfold rat_line_through_point_perpendicular_output_Z.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_line_through_point_perpendicular_negA_val_Z.
  unfold rat_line_through_point_perpendicular_Ay_val_Z.
  unfold rat_line_through_point_perpendicular_Bx_val_Z.
  unfold rat_line_through_point_perpendicular_C_val_Z.
  sepcon_assoc_change.
    change (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C")
      (rat_poly_sub_val_Z
        (rat_line_through_point_perpendicular_Ay_val_Z pv lv)
        (rat_line_through_point_perpendicular_Bx_val_Z pv lv)))
    with (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C")
      (rat_poly_sub_val_Z
        (rat_poly_mul_val_Z (rlv_A lv) (rpt_y pv))
        (rat_poly_mul_val_Z (rlv_B lv) (rpt_x pv)))).
    cbn [rlv_A rlv_B rlv_C rpt_x rpt_y].
    repeat cancel.
Qed.

Lemma proof_of_rat_line_through_point_perpendicular_entail_wit_2 : rat_line_through_point_perpendicular_entail_wit_2.
Proof.
  right.
  hnf; intros.
  apply proof_of_rat_line_through_point_perpendicular_entail_wit_2_split_goal_spatial; auto.
Qed. 

Lemma proof_of_rat_line_through_point_perpendicular_return_wit_1_split_goal_1 : rat_line_through_point_perpendicular_return_wit_1_split_goal_1.
Proof.
  hnf; intros.
  apply derivable1s_coq_prop_r.
  eapply rat_line_through_point_perpendicular_val_Z_spec.
  exact PreH2.
Qed.

Lemma proof_of_rat_line_through_point_perpendicular_return_wit_1_split_goal_spatial : rat_line_through_point_perpendicular_return_wit_1_split_goal_spatial.
Proof.
  hnf; intros.
  unfold rat_line_from_coeffs_spec_Z in PreH1.
  subst rv.
  unfold rat_line_through_point_perpendicular_workspace_store_Z.
  unfold rat_point_store_Z, rat_line_store_Z.
  unfold rat_line_through_point_perpendicular_output_Z.
  unfold rat_line_through_point_perpendicular_val_Z.
  unfold rat_line_from_coeffs_val_Z.
  unfold rat_line_through_point_perpendicular_negA_val_Z.
  unfold rat_line_through_point_perpendicular_Ay_val_Z.
  unfold rat_line_through_point_perpendicular_Bx_val_Z.
  unfold rat_line_through_point_perpendicular_C_val_Z.
  cbn [rlv_A rlv_B rlv_C].
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_line_through_point_perpendicular_return_wit_1 : rat_line_through_point_perpendicular_return_wit_1.
Proof.
  right.
  hnf; intros.
  apply _derivable1_andp_intros.
  - exact (proof_of_rat_line_through_point_perpendicular_return_wit_1_split_goal_1
      l_pre p_pre out_pre ws_pre lv pv rv PreH1 PreH2).
  - exact (proof_of_rat_line_through_point_perpendicular_return_wit_1_split_goal_spatial
      l_pre p_pre out_pre ws_pre lv pv rv PreH1 PreH2).
Qed. 

