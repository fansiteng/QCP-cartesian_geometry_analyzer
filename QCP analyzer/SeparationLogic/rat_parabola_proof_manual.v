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
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_parabola_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_parabola_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Require Import
      SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_parabola_abs_lib.
Local Open Scope sac.

Ltac parabola_solve_guard :=
  right; hnf; intros;
  apply derivable1s_coq_prop_r;
  match goal with
  | H : rat_parabola_param_point_guard_Z _ _ |- _ =>
      unfold rat_parabola_param_point_guard_Z in H; tauto
  | H : rat_parabola_conic_coeffs_guard_Z _ _ _ |- _ =>
      unfold rat_parabola_conic_coeffs_guard_Z in H; tauto
  end.

Lemma proof_of_rat_parabola_from_coeffs_return_wit_1 : rat_parabola_from_coeffs_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_parabola_from_coeffs_val_Z vv av lv dxv dyv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold rat_parabola_from_coeffs_spec_Z,
           rat_parabola_from_coeffs_val_Z.
    simpl.
    repeat split; reflexivity.
  - unfold rat_parabola_from_coeffs_val_Z.
    simpl.
    sepcon_assoc_change.
    sepcon_assoc_change.
    cancel.
Qed.
Lemma proof_of_rat_parabola_param_point_return_wit_1 : rat_parabola_param_point_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_parabola_param_point_val_Z pv tv).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_parabola_param_point_spec_R_refl.
  - unfold rat_parabola_param_result_Z,
           rat_parabola_param_point_val_Z,
           rat_parabola_param_out_x_val_Z,
           rat_parabola_param_out_y_val_Z,
           rat_parabola_param_x_shift_val_Z,
           rat_parabola_param_y_shift_val_Z,
           rat_parabola_param_axial_x_val_Z,
           rat_parabola_param_lateral_x_val_Z,
           rat_parabola_param_axial_y_val_Z,
           rat_parabola_param_lateral_y_val_Z,
           rat_parabola_param_axial_t2_val_Z,
           rat_parabola_param_lateral_t_val_Z,
           rat_parabola_param_t2_val_Z.
    simpl.
    cancel.
Qed.
Lemma proof_of_rat_parabola_param_point_partial_solve_wit_1_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_1_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_1_pure : rat_parabola_param_point_partial_solve_wit_1_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_2_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_2_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_2_pure : rat_parabola_param_point_partial_solve_wit_2_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_3_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_3_pure : rat_parabola_param_point_partial_solve_wit_3_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_4_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_4_pure : rat_parabola_param_point_partial_solve_wit_4_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_5_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_5_pure : rat_parabola_param_point_partial_solve_wit_5_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_6_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_6_pure : rat_parabola_param_point_partial_solve_wit_6_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_7_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_7_pure : rat_parabola_param_point_partial_solve_wit_7_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_8_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_8_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_8_pure : rat_parabola_param_point_partial_solve_wit_8_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_9_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_9_pure : rat_parabola_param_point_partial_solve_wit_9_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_10_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_10_pure : rat_parabola_param_point_partial_solve_wit_10_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_11_pure_split_goal_1 : rat_parabola_param_point_partial_solve_wit_11_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_param_point_partial_solve_wit_11_pure : rat_parabola_param_point_partial_solve_wit_11_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_return_wit_1 : rat_parabola_conic_coeffs_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_parabola_conic_coeffs_val_Z pv zerov twov).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_parabola_conic_coeffs_spec_R_refl.
  - unfold rat_parabola_conic_coeffs_result_Z,
           rat_parabola_conic_coeffs_val_Z,
           rat_parabola_raw_A_val_Z,
           rat_parabola_raw_B_val_Z,
           rat_parabola_raw_C_val_Z,
           rat_parabola_raw_D_val_Z,
           rat_parabola_raw_E_val_Z,
           rat_parabola_raw_F_val_Z,
           rat_parabola_raw_b_base_val_Z,
           rat_parabola_raw_b_twice_val_Z,
           rat_parabola_raw_d_left_seed_val_Z,
           rat_parabola_raw_d_left_core_val_Z,
           rat_parabola_raw_d_left_twice_val_Z,
           rat_parabola_raw_d_left_val_Z,
           rat_parabola_raw_d_right_val_Z,
           rat_parabola_raw_e_left_seed_val_Z,
           rat_parabola_raw_e_left_core_val_Z,
           rat_parabola_raw_e_left_val_Z,
           rat_parabola_raw_e_right_val_Z,
           rat_parabola_raw_f_left_val_Z,
           rat_parabola_raw_f_right_val_Z,
           rat_parabola_vertex_cross2_val_Z,
           rat_parabola_vertex_cross_val_Z,
           rat_parabola_vertex_cross_x_val_Z,
           rat_parabola_vertex_cross_y_val_Z,
           rat_parabola_vertex_dot_val_Z,
           rat_parabola_vertex_dot_x_val_Z,
           rat_parabola_vertex_dot_y_val_Z,
           rat_parabola_lateral_norm2_val_Z,
           rat_parabola_lateral2_val_Z,
           rat_parabola_axial_dir_norm_val_Z,
           rat_parabola_dir_norm2_val_Z,
           rat_parabola_dir_norm_val_Z,
           rat_parabola_dir_xy_val_Z,
           rat_parabola_dir_y2_val_Z,
           rat_parabola_dir_x2_val_Z.
    simpl.
    derivable1_refl_tac.
Qed.
Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_1_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_1_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_1_pure : rat_parabola_conic_coeffs_partial_solve_wit_1_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_2_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_2_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_2_pure : rat_parabola_conic_coeffs_partial_solve_wit_2_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_3_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_3_pure : rat_parabola_conic_coeffs_partial_solve_wit_3_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_4_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_4_pure : rat_parabola_conic_coeffs_partial_solve_wit_4_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_5_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_5_pure : rat_parabola_conic_coeffs_partial_solve_wit_5_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_6_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_6_pure : rat_parabola_conic_coeffs_partial_solve_wit_6_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_7_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_7_pure : rat_parabola_conic_coeffs_partial_solve_wit_7_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_8_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_8_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_8_pure : rat_parabola_conic_coeffs_partial_solve_wit_8_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_9_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_9_pure : rat_parabola_conic_coeffs_partial_solve_wit_9_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_10_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_10_pure : rat_parabola_conic_coeffs_partial_solve_wit_10_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_11_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_11_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_11_pure : rat_parabola_conic_coeffs_partial_solve_wit_11_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_12_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_12_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_12_pure : rat_parabola_conic_coeffs_partial_solve_wit_12_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_13_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_13_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_13_pure : rat_parabola_conic_coeffs_partial_solve_wit_13_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_14_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_14_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_14_pure : rat_parabola_conic_coeffs_partial_solve_wit_14_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_15_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_15_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_15_pure : rat_parabola_conic_coeffs_partial_solve_wit_15_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_16_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_16_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_16_pure : rat_parabola_conic_coeffs_partial_solve_wit_16_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_17_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_17_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_17_pure : rat_parabola_conic_coeffs_partial_solve_wit_17_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_18_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_18_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_18_pure : rat_parabola_conic_coeffs_partial_solve_wit_18_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_19_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_19_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_19_pure : rat_parabola_conic_coeffs_partial_solve_wit_19_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_20_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_20_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_20_pure : rat_parabola_conic_coeffs_partial_solve_wit_20_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_21_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_21_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_21_pure : rat_parabola_conic_coeffs_partial_solve_wit_21_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_22_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_22_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_22_pure : rat_parabola_conic_coeffs_partial_solve_wit_22_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_23_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_23_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_23_pure : rat_parabola_conic_coeffs_partial_solve_wit_23_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_24_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_24_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_24_pure : rat_parabola_conic_coeffs_partial_solve_wit_24_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_25_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_25_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_25_pure : rat_parabola_conic_coeffs_partial_solve_wit_25_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_26_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_26_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_26_pure : rat_parabola_conic_coeffs_partial_solve_wit_26_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_27_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_27_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_27_pure : rat_parabola_conic_coeffs_partial_solve_wit_27_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_28_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_28_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_28_pure : rat_parabola_conic_coeffs_partial_solve_wit_28_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_29_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_29_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_29_pure : rat_parabola_conic_coeffs_partial_solve_wit_29_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_30_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_30_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_30_pure : rat_parabola_conic_coeffs_partial_solve_wit_30_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_31_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_31_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_31_pure : rat_parabola_conic_coeffs_partial_solve_wit_31_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_32_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_32_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_32_pure : rat_parabola_conic_coeffs_partial_solve_wit_32_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_33_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_33_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_33_pure : rat_parabola_conic_coeffs_partial_solve_wit_33_pure.
Proof. parabola_solve_guard. Qed.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_34_pure_split_goal_1 : rat_parabola_conic_coeffs_partial_solve_wit_34_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_parabola_conic_coeffs_partial_solve_wit_34_pure : rat_parabola_conic_coeffs_partial_solve_wit_34_pure.
Proof. parabola_solve_guard. Qed.

