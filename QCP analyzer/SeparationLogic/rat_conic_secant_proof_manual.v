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
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_conic_secant_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_conic_secant_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Require Import
      SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_conic_secant_abs_lib.
Local Open Scope sac.

Ltac conic_secant_solve_guard :=
  right; hnf; intros;
  apply derivable1s_coq_prop_r;
  match goal with
  | H : rat_conic_secant_second_point_guard_Z _ _ _ _ |- _ =>
      unfold rat_conic_secant_second_point_guard_Z in H; tauto
  | H : rat_parabola_secant_second_point_guard_Z _ _ _ _ |- _ =>
      unfold rat_parabola_secant_second_point_guard_Z in H; tauto
  end.

Lemma proof_of_rat_conic_secant_second_point_return_wit_1 : rat_conic_secant_second_point_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_conic_secant_second_point_val_Z cv curvev givenv twov).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_conic_secant_second_point_spec_R_refl.
  - unfold rat_conic_secant_second_point_result_Z,
           rat_conic_secant_second_point_val_Z,
           rat_conic_secant_out_x_val_Z,
           rat_conic_secant_out_y_val_Z,
           rat_conic_secant_scale_dx_val_Z,
           rat_conic_secant_scale_dy_val_Z,
           rat_conic_secant_scale_val_Z,
           rat_conic_secant_neg_linear_val_Z,
           rat_conic_secant_linear_val_Z,
           rat_conic_secant_linear_sum3_val_Z,
           rat_conic_secant_linear_sum2_val_Z,
           rat_conic_secant_linear_sum1_val_Z,
           rat_conic_secant_linear_A_val_Z,
           rat_conic_secant_linear_A_raw_val_Z,
           rat_conic_secant_linear_B_val_Z,
           rat_conic_secant_linear_C_val_Z,
           rat_conic_secant_linear_C_raw_val_Z,
           rat_conic_secant_linear_D_val_Z,
           rat_conic_secant_linear_E_val_Z,
           rat_conic_secant_xy_cross_val_Z,
           rat_conic_secant_x0_dx_val_Z,
           rat_conic_secant_y0_dy_val_Z,
           rat_conic_secant_x0_dy_val_Z,
           rat_conic_secant_y0_dx_val_Z,
           rat_conic_secant_quad_val_Z,
           rat_conic_secant_quad_sum_val_Z,
           rat_conic_secant_quad_A_val_Z,
           rat_conic_secant_quad_B_val_Z,
           rat_conic_secant_quad_C_val_Z,
           rat_conic_secant_dx2_val_Z,
           rat_conic_secant_dy2_val_Z,
           rat_conic_secant_dxdy_val_Z,
           rat_conic_secant_dx_val_Z,
           rat_conic_secant_dy_val_Z.
    simpl.
    derivable1_refl_tac.
Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_1_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_1_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_1_pure : rat_conic_secant_second_point_partial_solve_wit_1_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_2_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_2_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_2_pure : rat_conic_secant_second_point_partial_solve_wit_2_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_3_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_3_pure : rat_conic_secant_second_point_partial_solve_wit_3_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_4_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_4_pure : rat_conic_secant_second_point_partial_solve_wit_4_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_5_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_5_pure : rat_conic_secant_second_point_partial_solve_wit_5_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_6_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_6_pure : rat_conic_secant_second_point_partial_solve_wit_6_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_7_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_7_pure : rat_conic_secant_second_point_partial_solve_wit_7_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_8_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_8_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_8_pure : rat_conic_secant_second_point_partial_solve_wit_8_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_9_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_9_pure : rat_conic_secant_second_point_partial_solve_wit_9_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_10_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_10_pure : rat_conic_secant_second_point_partial_solve_wit_10_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_11_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_11_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_11_pure : rat_conic_secant_second_point_partial_solve_wit_11_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_12_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_12_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_12_pure : rat_conic_secant_second_point_partial_solve_wit_12_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_13_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_13_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_13_pure : rat_conic_secant_second_point_partial_solve_wit_13_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_14_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_14_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_14_pure : rat_conic_secant_second_point_partial_solve_wit_14_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_15_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_15_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_15_pure : rat_conic_secant_second_point_partial_solve_wit_15_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_16_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_16_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_16_pure : rat_conic_secant_second_point_partial_solve_wit_16_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_17_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_17_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_17_pure : rat_conic_secant_second_point_partial_solve_wit_17_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_18_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_18_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_18_pure : rat_conic_secant_second_point_partial_solve_wit_18_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_19_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_19_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_19_pure : rat_conic_secant_second_point_partial_solve_wit_19_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_20_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_20_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_20_pure : rat_conic_secant_second_point_partial_solve_wit_20_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_21_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_21_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_21_pure : rat_conic_secant_second_point_partial_solve_wit_21_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_22_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_22_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_22_pure : rat_conic_secant_second_point_partial_solve_wit_22_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_23_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_23_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_23_pure : rat_conic_secant_second_point_partial_solve_wit_23_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_24_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_24_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_24_pure : rat_conic_secant_second_point_partial_solve_wit_24_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_25_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_25_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_25_pure : rat_conic_secant_second_point_partial_solve_wit_25_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_26_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_26_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_26_pure : rat_conic_secant_second_point_partial_solve_wit_26_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_27_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_27_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_27_pure : rat_conic_secant_second_point_partial_solve_wit_27_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_28_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_28_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_28_pure : rat_conic_secant_second_point_partial_solve_wit_28_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_29_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_29_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_29_pure : rat_conic_secant_second_point_partial_solve_wit_29_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_30_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_30_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_30_pure : rat_conic_secant_second_point_partial_solve_wit_30_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_31_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_31_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_31_pure : rat_conic_secant_second_point_partial_solve_wit_31_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_32_pure_split_goal_1 : rat_conic_secant_second_point_partial_solve_wit_32_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_rat_conic_secant_second_point_partial_solve_wit_32_pure : rat_conic_secant_second_point_partial_solve_wit_32_pure.
Proof. conic_secant_solve_guard. Qed. 

Lemma proof_of_rat_parabola_secant_second_point_return_wit_1 : rat_parabola_secant_second_point_return_wit_1.
Proof.
  right.
  hnf; intros.
  Exists (rat_parabola_secant_second_point_val_Z pv curvev givenv twov).
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply rat_parabola_secant_second_point_spec_R_refl.
  - unfold rat_parabola_secant_second_point_result_Z,
           rat_parabola_secant_second_point_val_Z,
           rat_parabola_secant_out_x_val_Z,
           rat_parabola_secant_out_y_val_Z,
           rat_parabola_secant_scale_dx_val_Z,
           rat_parabola_secant_scale_dy_val_Z,
           rat_parabola_secant_scale_val_Z,
           rat_parabola_secant_neg_linear_val_Z,
           rat_parabola_secant_linear_val_Z,
           rat_parabola_secant_linear_axial_val_Z,
           rat_parabola_secant_linear_lateral_val_Z,
           rat_parabola_secant_linear_axial_raw_val_Z,
           rat_parabola_secant_linear_axial_pre_val_Z,
           rat_parabola_secant_quad_val_Z,
           rat_parabola_secant_l2d2_val_Z,
           rat_parabola_secant_l2d_val_Z,
           rat_parabola_secant_l2d_left_val_Z,
           rat_parabola_secant_l2d_right_val_Z,
           rat_parabola_secant_l1d_val_Z,
           rat_parabola_secant_l1d_left_val_Z,
           rat_parabola_secant_l1d_right_val_Z,
           rat_parabola_secant_l20_val_Z,
           rat_parabola_secant_l20_left_val_Z,
           rat_parabola_secant_l20_right_val_Z,
           rat_parabola_secant_lateral_norm2_val_Z,
           rat_parabola_secant_lateral2_val_Z,
           rat_parabola_secant_axial_dir_norm_val_Z,
           rat_parabola_secant_dir_norm2_val_Z,
           rat_parabola_secant_dir_norm_val_Z,
           rat_parabola_secant_dir_x2_val_Z,
           rat_parabola_secant_dir_y2_val_Z,
           rat_parabola_secant_rel_x_val_Z,
           rat_parabola_secant_rel_y_val_Z,
           rat_parabola_secant_line_dx_val_Z,
           rat_parabola_secant_line_dy_val_Z.
    simpl.
    derivable1_refl_tac.
Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_1_pure : rat_parabola_secant_second_point_partial_solve_wit_1_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_2_pure : rat_parabola_secant_second_point_partial_solve_wit_2_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_3_pure : rat_parabola_secant_second_point_partial_solve_wit_3_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_4_pure : rat_parabola_secant_second_point_partial_solve_wit_4_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_5_pure : rat_parabola_secant_second_point_partial_solve_wit_5_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_6_pure : rat_parabola_secant_second_point_partial_solve_wit_6_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_7_pure : rat_parabola_secant_second_point_partial_solve_wit_7_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_8_pure : rat_parabola_secant_second_point_partial_solve_wit_8_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_9_pure : rat_parabola_secant_second_point_partial_solve_wit_9_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_10_pure : rat_parabola_secant_second_point_partial_solve_wit_10_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_11_pure : rat_parabola_secant_second_point_partial_solve_wit_11_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_12_pure : rat_parabola_secant_second_point_partial_solve_wit_12_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_13_pure : rat_parabola_secant_second_point_partial_solve_wit_13_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_14_pure : rat_parabola_secant_second_point_partial_solve_wit_14_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_15_pure : rat_parabola_secant_second_point_partial_solve_wit_15_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_16_pure : rat_parabola_secant_second_point_partial_solve_wit_16_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_17_pure : rat_parabola_secant_second_point_partial_solve_wit_17_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_18_pure : rat_parabola_secant_second_point_partial_solve_wit_18_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_19_pure : rat_parabola_secant_second_point_partial_solve_wit_19_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_20_pure : rat_parabola_secant_second_point_partial_solve_wit_20_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_21_pure : rat_parabola_secant_second_point_partial_solve_wit_21_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_22_pure : rat_parabola_secant_second_point_partial_solve_wit_22_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_23_pure : rat_parabola_secant_second_point_partial_solve_wit_23_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_24_pure : rat_parabola_secant_second_point_partial_solve_wit_24_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_25_pure : rat_parabola_secant_second_point_partial_solve_wit_25_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_26_pure : rat_parabola_secant_second_point_partial_solve_wit_26_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_27_pure : rat_parabola_secant_second_point_partial_solve_wit_27_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_28_pure : rat_parabola_secant_second_point_partial_solve_wit_28_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_29_pure : rat_parabola_secant_second_point_partial_solve_wit_29_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_30_pure : rat_parabola_secant_second_point_partial_solve_wit_30_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_31_pure : rat_parabola_secant_second_point_partial_solve_wit_31_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_32_pure : rat_parabola_secant_second_point_partial_solve_wit_32_pure.
Proof. conic_secant_solve_guard. Qed.

Lemma proof_of_rat_parabola_secant_second_point_partial_solve_wit_33_pure : rat_parabola_secant_second_point_partial_solve_wit_33_pure.
Proof. conic_secant_solve_guard. Qed.
