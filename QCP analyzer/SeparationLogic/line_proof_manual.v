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
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import line_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import line_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.angle_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_intersection_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_extra_lib.
Local Open Scope sac.

Ltac line_break_call_ready :=
  repeat match goal with
  | H : line_through_point_angle_positive_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold line_through_point_angle_positive_call_ready_Z in H
  | H : line_through_point_angle_negative_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold line_through_point_angle_negative_call_ready_Z in H
  | H : _ /\ _ |- _ =>
      destruct H as [? H]
  | H : poly_frac_mul_call_ready_Z _ _ _ _ _ _ |- _ =>
      unfold poly_frac_mul_call_ready_Z in H;
      let Hn := fresh "Hn" in
      let Hm := fresh "Hm" in
      let Hnmax := fresh "Hnmax" in
      let Hmmax := fresh "Hmmax" in
      destruct H as [Hn [Hm [Hnmax [Hmmax _]]]]
  | H : poly_frac_add_call_ready_Z _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold poly_frac_add_call_ready_Z in H;
      let Hn := fresh "Hn" in
      let Hm := fresh "Hm" in
      let Hnmax := fresh "Hnmax" in
      let Hmmax := fresh "Hmmax" in
      destruct H as [Hn [Hm [Hnmax [Hmmax _]]]]
  | H : poly_frac_sub_call_ready_Z _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold poly_frac_sub_call_ready_Z in H;
      let Hn := fresh "Hn" in
      let Hm := fresh "Hm" in
      let Hnmax := fresh "Hnmax" in
      let Hmmax := fresh "Hmmax" in
      destruct H as [Hn [Hm [Hnmax [Hmmax _]]]]
  | H : rat_poly_pad_call_ready_Z _ _ _ _ _ _ |- _ =>
      unfold rat_poly_pad_call_ready_Z in H;
      let Hn := fresh "Hn" in
      let Hm := fresh "Hm" in
      let Hnle := fresh "Hnle" in
      let Hmle := fresh "Hmle" in
      let Hnmax := fresh "Hnmax" in
      let Hmmax := fresh "Hmmax" in
      destruct H as [Hn [Hm [Hnle [Hmle [Hnmax [Hmmax _]]]]]]
  | H : rat_poly_neg_call_ready_Z _ _ _ _ |- _ =>
      unfold rat_poly_neg_call_ready_Z in H;
      let Hn := fresh "Hn" in
      let Hm := fresh "Hm" in
      let Hnmax := fresh "Hnmax" in
      let Hmmax := fresh "Hmmax" in
      destruct H as [Hn [Hm [Hnmax [Hmmax _]]]]
  end.

Ltac line_clear_non_arith :=
  repeat match goal with
  | H : _ <> _ |- _ => clear H
  | H : poly_frac_add_spec_R _ _ _ _ _ _ |- _ => clear H
  | H : poly_frac_sub_spec_R _ _ _ _ _ _ |- _ => clear H
  | H : poly_frac_mul_spec_R _ _ _ _ _ _ |- _ => clear H
  | H : rat_poly_pad_spec_R _ _ _ _ _ _ |- _ => clear H
  | H : rat_poly_neg_spec_R _ _ _ _ |- _ => clear H
  end.

Ltac line_break_angle_degree_safe :=
  repeat match goal with
  | H : line_through_point_angle_positive_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hdeg := fresh "Hdeg" in
      unfold line_through_point_angle_positive_call_ready_Z in H;
      destruct H as [Hdeg H]
  | H : line_through_point_angle_negative_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hdeg := fresh "Hdeg" in
      unfold line_through_point_angle_negative_call_ready_Z in H;
      destruct H as [Hdeg H]
  | H : line_angle_degree_safe_Z _ _ |- _ =>
      unfold line_angle_degree_safe_Z,
             line_angle_coeff_num_deg_Z,
             line_angle_coeff_den_deg_Z,
             line_angle_c_num_deg_Z,
             line_angle_c_den_deg_Z in H;
      repeat match type of H with
      | _ /\ _ => destruct H as [? H]
      end
  end.

Ltac line_solve_pure_bound :=
  apply derivable1s_coq_prop_r;
  line_break_angle_degree_safe;
  line_clear_non_arith;
  unfold line_angle_coeff_num_deg_Z,
         line_angle_coeff_den_deg_Z,
         line_angle_c_num_deg_Z,
         line_angle_c_den_deg_Z in *;
  lia.

Ltac line_solve_safety :=
  solve
    [ hnf; left; intros;
      repeat cancel
    | hnf; right; intros;
      repeat cancel
    | hnf; left; intros;
      repeat match goal with
      | |- _ |-- _ && _ => apply _derivable1_andp_intros
      end;
      line_solve_pure_bound
    | hnf; right; intros;
      repeat match goal with
      | |- _ |-- _ && _ => apply _derivable1_andp_intros
      end;
      line_solve_pure_bound
    | hnf; intros;
      repeat match goal with
      | |- _ |-- _ && _ => apply _derivable1_andp_intros
      end;
      apply derivable1s_coq_prop_r;
      lia
    | hnf; intros; repeat cancel ].

Ltac line_solve_angle_partial_pure :=
  hnf; right; intros;
  apply derivable1s_coq_prop_r;
  match goal with
  | H : line_through_point_angle_positive_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold line_through_point_angle_positive_call_ready_Z in H;
      destruct H as
        [? [HdotA [HdetB [HcombA [HdetA [HdotB [HcombB [HpadX [HpadY [HmulAx [HmulBy [HaddC HnegC]]]]]]]]]]]];
      first [ exact HdotA | exact HdetB | exact HcombA | exact HdetA
            | exact HdotB | exact HcombB | exact HpadX | exact HpadY
            | exact HmulAx | exact HmulBy | exact HaddC | exact HnegC ]
  | H : line_through_point_angle_negative_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold line_through_point_angle_negative_call_ready_Z in H;
      destruct H as
        [? [HdotA [HdetB [HcombA [HdetA [HdotB [HcombB [HpadX [HpadY [HmulAx [HmulBy [HaddC HnegC]]]]]]]]]]]];
      first [ exact HdotA | exact HdetB | exact HcombA | exact HdetA
            | exact HdotB | exact HcombB | exact HpadX | exact HpadY
            | exact HmulAx | exact HmulBy | exact HaddC | exact HnegC ]
  end.

Ltac line_solve_angle_return :=
  left; intros;
  unfold line_through_point_angle_positive_result_frame_Z,
         line_through_point_angle_negative_result_frame_Z,
         line_angle_result_frame_Z;
  repeat progress unfold
         line_angle_coeff_num_deg_Z,
         line_angle_coeff_den_deg_Z,
         line_angle_c_num_deg_Z,
         line_angle_c_den_deg_Z,
         line_angle_dotA_num_Z,
         line_angle_dotA_den_Z,
         line_angle_detB_num_Z,
         line_angle_detB_den_Z,
         line_angle_detA_num_Z,
         line_angle_detA_den_Z,
         line_angle_dotB_num_Z,
         line_angle_dotB_den_Z,
         line_angle_positive_A_num_Z,
         line_angle_positive_A_den_Z,
         line_angle_positive_B_num_Z,
         line_angle_positive_B_den_Z,
         line_angle_negative_A_num_Z,
         line_angle_negative_A_den_Z,
         line_angle_negative_B_num_Z,
         line_angle_negative_B_den_Z,
         line_angle_ax_num_Z,
         line_angle_ax_den_Z,
         line_angle_by_num_Z,
         line_angle_by_den_Z,
         line_angle_c_pre_num_Z,
         line_angle_c_pre_den_Z;
  repeat cancel.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_1 : rat_line_through_point_angle_positive_impl_safety_wit_1.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_2 : rat_line_through_point_angle_positive_impl_safety_wit_2.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_3 : rat_line_through_point_angle_positive_impl_safety_wit_3.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_4 : rat_line_through_point_angle_positive_impl_safety_wit_4.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_5 : rat_line_through_point_angle_positive_impl_safety_wit_5.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_6 : rat_line_through_point_angle_positive_impl_safety_wit_6.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_7 : rat_line_through_point_angle_positive_impl_safety_wit_7.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_8 : rat_line_through_point_angle_positive_impl_safety_wit_8.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_9 : rat_line_through_point_angle_positive_impl_safety_wit_9.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_10 : rat_line_through_point_angle_positive_impl_safety_wit_10.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_11 : rat_line_through_point_angle_positive_impl_safety_wit_11.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_12 : rat_line_through_point_angle_positive_impl_safety_wit_12.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_13 : rat_line_through_point_angle_positive_impl_safety_wit_13.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_14 : rat_line_through_point_angle_positive_impl_safety_wit_14.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_15 : rat_line_through_point_angle_positive_impl_safety_wit_15.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_16 : rat_line_through_point_angle_positive_impl_safety_wit_16.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_17 : rat_line_through_point_angle_positive_impl_safety_wit_17.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_18 : rat_line_through_point_angle_positive_impl_safety_wit_18.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_19 : rat_line_through_point_angle_positive_impl_safety_wit_19.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_20 : rat_line_through_point_angle_positive_impl_safety_wit_20.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_21 : rat_line_through_point_angle_positive_impl_safety_wit_21.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_22 : rat_line_through_point_angle_positive_impl_safety_wit_22.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_23 : rat_line_through_point_angle_positive_impl_safety_wit_23.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_24 : rat_line_through_point_angle_positive_impl_safety_wit_24.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_25 : rat_line_through_point_angle_positive_impl_safety_wit_25.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_26 : rat_line_through_point_angle_positive_impl_safety_wit_26.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_27 : rat_line_through_point_angle_positive_impl_safety_wit_27.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_28 : rat_line_through_point_angle_positive_impl_safety_wit_28.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_29 : rat_line_through_point_angle_positive_impl_safety_wit_29.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_30 : rat_line_through_point_angle_positive_impl_safety_wit_30.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_31 : rat_line_through_point_angle_positive_impl_safety_wit_31.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_32 : rat_line_through_point_angle_positive_impl_safety_wit_32.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_33 : rat_line_through_point_angle_positive_impl_safety_wit_33.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_34 : rat_line_through_point_angle_positive_impl_safety_wit_34.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_35 : rat_line_through_point_angle_positive_impl_safety_wit_35.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_safety_wit_36 : rat_line_through_point_angle_positive_impl_safety_wit_36.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_return_wit_1 : rat_line_through_point_angle_positive_impl_return_wit_1.
Proof.
  unfold rat_line_through_point_angle_positive_impl_return_wit_1.
  line_solve_angle_return.
Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_1 : rat_line_through_point_angle_negative_impl_safety_wit_1.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_2 : rat_line_through_point_angle_negative_impl_safety_wit_2.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_3 : rat_line_through_point_angle_negative_impl_safety_wit_3.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_4 : rat_line_through_point_angle_negative_impl_safety_wit_4.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_5 : rat_line_through_point_angle_negative_impl_safety_wit_5.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_6 : rat_line_through_point_angle_negative_impl_safety_wit_6.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_7 : rat_line_through_point_angle_negative_impl_safety_wit_7.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_8 : rat_line_through_point_angle_negative_impl_safety_wit_8.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_9 : rat_line_through_point_angle_negative_impl_safety_wit_9.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_10 : rat_line_through_point_angle_negative_impl_safety_wit_10.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_11 : rat_line_through_point_angle_negative_impl_safety_wit_11.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_12 : rat_line_through_point_angle_negative_impl_safety_wit_12.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_13 : rat_line_through_point_angle_negative_impl_safety_wit_13.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_14 : rat_line_through_point_angle_negative_impl_safety_wit_14.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_15 : rat_line_through_point_angle_negative_impl_safety_wit_15.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_16 : rat_line_through_point_angle_negative_impl_safety_wit_16.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_17 : rat_line_through_point_angle_negative_impl_safety_wit_17.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_18 : rat_line_through_point_angle_negative_impl_safety_wit_18.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_19 : rat_line_through_point_angle_negative_impl_safety_wit_19.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_20 : rat_line_through_point_angle_negative_impl_safety_wit_20.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_21 : rat_line_through_point_angle_negative_impl_safety_wit_21.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_22 : rat_line_through_point_angle_negative_impl_safety_wit_22.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_23 : rat_line_through_point_angle_negative_impl_safety_wit_23.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_24 : rat_line_through_point_angle_negative_impl_safety_wit_24.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_25 : rat_line_through_point_angle_negative_impl_safety_wit_25.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_26 : rat_line_through_point_angle_negative_impl_safety_wit_26.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_27 : rat_line_through_point_angle_negative_impl_safety_wit_27.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_28 : rat_line_through_point_angle_negative_impl_safety_wit_28.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_29 : rat_line_through_point_angle_negative_impl_safety_wit_29.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_30 : rat_line_through_point_angle_negative_impl_safety_wit_30.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_31 : rat_line_through_point_angle_negative_impl_safety_wit_31.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_32 : rat_line_through_point_angle_negative_impl_safety_wit_32.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_33 : rat_line_through_point_angle_negative_impl_safety_wit_33.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_34 : rat_line_through_point_angle_negative_impl_safety_wit_34.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_35 : rat_line_through_point_angle_negative_impl_safety_wit_35.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_safety_wit_36 : rat_line_through_point_angle_negative_impl_safety_wit_36.
Proof. line_solve_safety. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_return_wit_1 : rat_line_through_point_angle_negative_impl_return_wit_1.
Proof.
  unfold rat_line_through_point_angle_negative_impl_return_wit_1.
  line_solve_angle_return.
Qed.

Module line_proof_auto.

Lemma proof_of_rat_line_from_points_impl_return_wit_1 : rat_line_from_points_impl_return_wit_1.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_return_wit_1.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_1_pure : rat_line_from_points_impl_partial_solve_wit_1_pure.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_1_pure.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_1 : rat_line_from_points_impl_partial_solve_wit_1.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_1.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_2_pure : rat_line_from_points_impl_partial_solve_wit_2_pure.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_2_pure.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_2 : rat_line_from_points_impl_partial_solve_wit_2.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_2.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_3_pure : rat_line_from_points_impl_partial_solve_wit_3_pure.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_3_pure.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_3 : rat_line_from_points_impl_partial_solve_wit_3.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_3.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_4_pure : rat_line_from_points_impl_partial_solve_wit_4_pure.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_4_pure.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_4 : rat_line_from_points_impl_partial_solve_wit_4.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_4.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_5_pure : rat_line_from_points_impl_partial_solve_wit_5_pure.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_5_pure.
Qed.

Lemma proof_of_rat_line_from_points_impl_partial_solve_wit_5 : rat_line_from_points_impl_partial_solve_wit_5.
Proof.
  exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_from_points_impl_partial_solve_wit_5.
Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_return_wit_1 : rat_line_normalize_nonvertical_impl_return_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_return_wit_1. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_1_pure : rat_line_normalize_nonvertical_impl_partial_solve_wit_1_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_1_pure. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_1 : rat_line_normalize_nonvertical_impl_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_1. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_2_pure : rat_line_normalize_nonvertical_impl_partial_solve_wit_2_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_2_pure. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_2 : rat_line_normalize_nonvertical_impl_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_2. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_3_pure : rat_line_normalize_nonvertical_impl_partial_solve_wit_3_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_3_pure. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_3 : rat_line_normalize_nonvertical_impl_partial_solve_wit_3.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_3. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_4_pure : rat_line_normalize_nonvertical_impl_partial_solve_wit_4_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_4_pure. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_4 : rat_line_normalize_nonvertical_impl_partial_solve_wit_4.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_4. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_5_pure : rat_line_normalize_nonvertical_impl_partial_solve_wit_5_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_5_pure. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_5 : rat_line_normalize_nonvertical_impl_partial_solve_wit_5.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_5. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_6_pure : rat_line_normalize_nonvertical_impl_partial_solve_wit_6_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_6_pure. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_6 : rat_line_normalize_nonvertical_impl_partial_solve_wit_6.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_6. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_7_pure : rat_line_normalize_nonvertical_impl_partial_solve_wit_7_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_7_pure. Qed.

Lemma proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_7 : rat_line_normalize_nonvertical_impl_partial_solve_wit_7.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_nonvertical_impl_partial_solve_wit_7. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_return_wit_1 : rat_line_normalize_vertical_impl_return_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_return_wit_1. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_1_pure : rat_line_normalize_vertical_impl_partial_solve_wit_1_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_1_pure. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_1 : rat_line_normalize_vertical_impl_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_1. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_2_pure : rat_line_normalize_vertical_impl_partial_solve_wit_2_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_2_pure. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_2 : rat_line_normalize_vertical_impl_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_2. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_3_pure : rat_line_normalize_vertical_impl_partial_solve_wit_3_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_3_pure. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_3 : rat_line_normalize_vertical_impl_partial_solve_wit_3.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_3. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_4_pure : rat_line_normalize_vertical_impl_partial_solve_wit_4_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_4_pure. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_4 : rat_line_normalize_vertical_impl_partial_solve_wit_4.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_4. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_5_pure : rat_line_normalize_vertical_impl_partial_solve_wit_5_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_5_pure. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_5 : rat_line_normalize_vertical_impl_partial_solve_wit_5.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_5. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_6_pure : rat_line_normalize_vertical_impl_partial_solve_wit_6_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_6_pure. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_6 : rat_line_normalize_vertical_impl_partial_solve_wit_6.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_6. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_7_pure : rat_line_normalize_vertical_impl_partial_solve_wit_7_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_7_pure. Qed.

Lemma proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_7 : rat_line_normalize_vertical_impl_partial_solve_wit_7.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_normalize_vertical_impl_partial_solve_wit_7. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_return_wit_1 : rat_line_through_point_parallel_impl_return_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_return_wit_1. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_1_pure : rat_line_through_point_parallel_impl_partial_solve_wit_1_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_1_pure. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_1 : rat_line_through_point_parallel_impl_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_1. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_2_pure : rat_line_through_point_parallel_impl_partial_solve_wit_2_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_2_pure. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_2 : rat_line_through_point_parallel_impl_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_2. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_3_pure : rat_line_through_point_parallel_impl_partial_solve_wit_3_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_3_pure. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_3 : rat_line_through_point_parallel_impl_partial_solve_wit_3.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_3. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_4_pure : rat_line_through_point_parallel_impl_partial_solve_wit_4_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_4_pure. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_4 : rat_line_through_point_parallel_impl_partial_solve_wit_4.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_4. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_5_pure : rat_line_through_point_parallel_impl_partial_solve_wit_5_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_5_pure. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_5 : rat_line_through_point_parallel_impl_partial_solve_wit_5.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_5. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_6_pure : rat_line_through_point_parallel_impl_partial_solve_wit_6_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_6_pure. Qed.

Lemma proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_6 : rat_line_through_point_parallel_impl_partial_solve_wit_6.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_parallel_impl_partial_solve_wit_6. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_return_wit_1 : rat_line_through_point_perpendicular_impl_return_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_return_wit_1. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_1_pure : rat_line_through_point_perpendicular_impl_partial_solve_wit_1_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_1_pure. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_1 : rat_line_through_point_perpendicular_impl_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_1. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_2_pure : rat_line_through_point_perpendicular_impl_partial_solve_wit_2_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_2_pure. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_2 : rat_line_through_point_perpendicular_impl_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_2. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_3_pure : rat_line_through_point_perpendicular_impl_partial_solve_wit_3_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_3_pure. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_3 : rat_line_through_point_perpendicular_impl_partial_solve_wit_3.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_3. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_4_pure : rat_line_through_point_perpendicular_impl_partial_solve_wit_4_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_4_pure. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_4 : rat_line_through_point_perpendicular_impl_partial_solve_wit_4.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_4. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_5_pure : rat_line_through_point_perpendicular_impl_partial_solve_wit_5_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_5_pure. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_5 : rat_line_through_point_perpendicular_impl_partial_solve_wit_5.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_5. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_6_pure : rat_line_through_point_perpendicular_impl_partial_solve_wit_6_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_6_pure. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_6 : rat_line_through_point_perpendicular_impl_partial_solve_wit_6.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_6. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_7_pure : rat_line_through_point_perpendicular_impl_partial_solve_wit_7_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_7_pure. Qed.

Lemma proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_7 : rat_line_through_point_perpendicular_impl_partial_solve_wit_7.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_perpendicular_impl_partial_solve_wit_7. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_1_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_1_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_1 : rat_line_through_point_angle_positive_impl_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_1. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_2_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_2_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_2 : rat_line_through_point_angle_positive_impl_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_2. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_3_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_3_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_3 : rat_line_through_point_angle_positive_impl_partial_solve_wit_3.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_3. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_4_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_4_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_4 : rat_line_through_point_angle_positive_impl_partial_solve_wit_4.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_4. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_5_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_5_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_5 : rat_line_through_point_angle_positive_impl_partial_solve_wit_5.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_5. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_6_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_6_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_6 : rat_line_through_point_angle_positive_impl_partial_solve_wit_6.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_6. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_7_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_7_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_7 : rat_line_through_point_angle_positive_impl_partial_solve_wit_7.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_7. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_8_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_8_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_8 : rat_line_through_point_angle_positive_impl_partial_solve_wit_8.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_8. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_9_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_9_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_9 : rat_line_through_point_angle_positive_impl_partial_solve_wit_9.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_9. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_10_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_10_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_10 : rat_line_through_point_angle_positive_impl_partial_solve_wit_10.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_10. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_11_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_11_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_11 : rat_line_through_point_angle_positive_impl_partial_solve_wit_11.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_11. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_12_pure : rat_line_through_point_angle_positive_impl_partial_solve_wit_12_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_12 : rat_line_through_point_angle_positive_impl_partial_solve_wit_12.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_positive_impl_partial_solve_wit_12. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_1_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_1_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_1 : rat_line_through_point_angle_negative_impl_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_1. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_2_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_2_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_2 : rat_line_through_point_angle_negative_impl_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_2. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_3_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_3_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_3 : rat_line_through_point_angle_negative_impl_partial_solve_wit_3.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_3. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_4_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_4_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_4 : rat_line_through_point_angle_negative_impl_partial_solve_wit_4.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_4. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_5_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_5_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_5 : rat_line_through_point_angle_negative_impl_partial_solve_wit_5.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_5. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_6_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_6_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_6 : rat_line_through_point_angle_negative_impl_partial_solve_wit_6.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_6. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_7_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_7_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_7 : rat_line_through_point_angle_negative_impl_partial_solve_wit_7.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_7. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_8_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_8_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_8 : rat_line_through_point_angle_negative_impl_partial_solve_wit_8.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_8. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_9_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_9_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_9 : rat_line_through_point_angle_negative_impl_partial_solve_wit_9.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_9. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_10_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_10_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_10 : rat_line_through_point_angle_negative_impl_partial_solve_wit_10.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_10. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_11_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_11_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_11 : rat_line_through_point_angle_negative_impl_partial_solve_wit_11.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_11. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_12_pure : rat_line_through_point_angle_negative_impl_partial_solve_wit_12_pure.
Proof. line_solve_angle_partial_pure. Qed.

Lemma proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_12 : rat_line_through_point_angle_negative_impl_partial_solve_wit_12.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_rat_line_through_point_angle_negative_impl_partial_solve_wit_12. Qed.

Lemma proof_of_line_max_int_return_wit_1 : line_max_int_return_wit_1.
Proof.
  hnf; left; intros.
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end.
  - apply derivable1s_coq_prop_r. unfold line_max_Z. lia.
  - apply derivable1s_coq_prop_r. lia.
  - apply derivable1s_coq_prop_r. lia.
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_line_max_int_return_wit_2 : line_max_int_return_wit_2.
Proof.
  hnf; left; intros.
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end.
  - apply derivable1s_coq_prop_r. unfold line_max_Z. lia.
  - apply derivable1s_coq_prop_r. lia.
  - apply derivable1s_coq_prop_r. lia.
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_line_rat_poly_pad_pair_entail_wit_1 : line_rat_poly_pad_pair_entail_wit_1.
Proof.
  unfold line_rat_poly_pad_pair_entail_wit_1.
  right; intros.
  subst.
  unfold rat_poly_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_line_rat_poly_pad_pair_entail_wit_2 : line_rat_poly_pad_pair_entail_wit_2.
Proof.
  unfold line_rat_poly_pad_pair_entail_wit_2.
  right; intros.
  subst.
  unfold rat_poly_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_line_rat_poly_pad_pair_return_wit_1 : line_rat_poly_pad_pair_return_wit_1.
Proof.
  unfold line_rat_poly_pad_pair_return_wit_1.
  intros.
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end.
  - apply derivable1s_coq_prop_r; exact PreH1.
  - apply derivable1s_coq_prop_r; exact PreH2.
  - unfold rat_poly_store_Z.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_line_rat_poly_pad_pair_partial_solve_wit_1_pure : line_rat_poly_pad_pair_partial_solve_wit_1_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_pad_pair_partial_solve_wit_1_pure. Qed.

Lemma proof_of_line_rat_poly_pad_pair_partial_solve_wit_1 : line_rat_poly_pad_pair_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_pad_pair_partial_solve_wit_1. Qed.

Lemma proof_of_line_rat_poly_pad_pair_partial_solve_wit_2_pure : line_rat_poly_pad_pair_partial_solve_wit_2_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_pad_pair_partial_solve_wit_2_pure. Qed.

Lemma proof_of_line_rat_poly_pad_pair_partial_solve_wit_2 : line_rat_poly_pad_pair_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_pad_pair_partial_solve_wit_2. Qed.

Lemma proof_of_line_rat_poly_pad_pair_partial_solve_wit_3_pure : line_rat_poly_pad_pair_partial_solve_wit_3_pure.
Proof.
  unfold line_rat_poly_pad_pair_partial_solve_wit_3_pure.
  intros.
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end;
  try solve [apply derivable1s_coq_prop_r; auto; try lia].
Qed.

Lemma proof_of_line_rat_poly_pad_pair_partial_solve_wit_3 : line_rat_poly_pad_pair_partial_solve_wit_3.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_pad_pair_partial_solve_wit_3. Qed.

Lemma proof_of_line_rat_poly_pad_pair_partial_solve_wit_4_pure : line_rat_poly_pad_pair_partial_solve_wit_4_pure.
Proof.
  unfold line_rat_poly_pad_pair_partial_solve_wit_4_pure.
  intros.
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end;
  try solve [apply derivable1s_coq_prop_r; auto; try lia].
Qed.

Lemma proof_of_line_rat_poly_pad_pair_partial_solve_wit_4 : line_rat_poly_pad_pair_partial_solve_wit_4.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_pad_pair_partial_solve_wit_4. Qed.

Lemma proof_of_line_rat_poly_add_general_return_wit_1 : line_rat_poly_add_general_return_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_add_general_return_wit_1. Qed.

Lemma proof_of_line_rat_poly_add_general_partial_solve_wit_1_pure : line_rat_poly_add_general_partial_solve_wit_1_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_add_general_partial_solve_wit_1_pure. Qed.

Lemma proof_of_line_rat_poly_add_general_partial_solve_wit_1 : line_rat_poly_add_general_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_add_general_partial_solve_wit_1. Qed.

Lemma proof_of_line_rat_poly_add_general_partial_solve_wit_2_pure : line_rat_poly_add_general_partial_solve_wit_2_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_add_general_partial_solve_wit_2_pure. Qed.

Lemma proof_of_line_rat_poly_add_general_partial_solve_wit_2 : line_rat_poly_add_general_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_add_general_partial_solve_wit_2. Qed.

Lemma proof_of_line_rat_poly_sub_general_return_wit_1 : line_rat_poly_sub_general_return_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_sub_general_return_wit_1. Qed.

Lemma proof_of_line_rat_poly_sub_general_partial_solve_wit_1_pure : line_rat_poly_sub_general_partial_solve_wit_1_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_sub_general_partial_solve_wit_1_pure. Qed.

Lemma proof_of_line_rat_poly_sub_general_partial_solve_wit_1 : line_rat_poly_sub_general_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_sub_general_partial_solve_wit_1. Qed.

Lemma proof_of_line_rat_poly_sub_general_partial_solve_wit_2_pure : line_rat_poly_sub_general_partial_solve_wit_2_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_sub_general_partial_solve_wit_2_pure. Qed.

Lemma proof_of_line_rat_poly_sub_general_partial_solve_wit_2 : line_rat_poly_sub_general_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_sub_general_partial_solve_wit_2. Qed.

Lemma proof_of_line_rat_poly_mul_general_return_wit_1 : line_rat_poly_mul_general_return_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_mul_general_return_wit_1. Qed.

Lemma proof_of_line_rat_poly_mul_general_partial_solve_wit_1_pure : line_rat_poly_mul_general_partial_solve_wit_1_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_mul_general_partial_solve_wit_1_pure. Qed.

Lemma proof_of_line_rat_poly_mul_general_partial_solve_wit_1 : line_rat_poly_mul_general_partial_solve_wit_1.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_mul_general_partial_solve_wit_1. Qed.

Lemma proof_of_line_rat_poly_mul_general_partial_solve_wit_2_pure : line_rat_poly_mul_general_partial_solve_wit_2_pure.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_mul_general_partial_solve_wit_2_pure. Qed.

Lemma proof_of_line_rat_poly_mul_general_partial_solve_wit_2 : line_rat_poly_mul_general_partial_solve_wit_2.
Proof. exact SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_proof_auto.proof_of_line_rat_poly_mul_general_partial_solve_wit_2. Qed.

End line_proof_auto.
