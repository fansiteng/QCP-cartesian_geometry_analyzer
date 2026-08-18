Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import ellipse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Logic.SeparationLogic.ProofTheory.DerivedRules.
Require Import Logic.SeparationLogic.ProofTheory.SeparationLogic.
Require Import Logic.PropositionalLogic.ProofTheory.Intuitionistic.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_model.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_extra_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.ellipse_frame_lib.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Ltac ellipse_split_andp :=
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end.

Ltac ellipse_unfold_low_ready_in H :=
  unfold rat_poly_square_general_call_ready_Z in H;
  unfold rat_poly_add_general_call_ready_Z in H;
  unfold rat_poly_sub_general_call_ready_Z in H;
  unfold rat_poly_mul_general_call_ready_Z in H;
  unfold rat_poly_div_general_call_ready_Z in H;
  unfold rat_poly_pad_pair_call_ready_Z in H;
  unfold rat_poly_pad_call_ready_Z in H;
  unfold poly_frac_add_call_ready_Z in H;
  unfold poly_frac_sub_call_ready_Z in H;
  unfold poly_frac_mul_call_ready_Z in H;
  unfold poly_frac_div_call_ready_Z in H.

Ltac ellipse_prepare_ready_hyps :=
  try match goal with
  | H : rat_ellipse_param_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hready := fresh "Hready_param" in
      pose proof H as Hready;
      unfold rat_ellipse_param_call_ready_Z in Hready;
      ellipse_unfold_low_ready_in Hready
  end;
  try match goal with
  | H : rat_ellipse_param_after_t2_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hready := fresh "Hready_param_t2" in
      pose proof H as Hready;
      unfold rat_ellipse_param_after_t2_ready_Z in Hready;
      ellipse_unfold_low_ready_in Hready
  end;
  try match goal with
  | H : rat_ellipse_missed_point_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hready := fresh "Hready_missed" in
      pose proof H as Hready;
      unfold rat_ellipse_missed_point_call_ready_Z in Hready;
      ellipse_unfold_low_ready_in Hready
  end;
  try match goal with
  | H : rat_ellipse_conic_raw_d_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hready := fresh "Hready_raw_d" in
      pose proof H as Hready;
      unfold rat_ellipse_conic_raw_d_ready_Z in Hready;
      ellipse_unfold_low_ready_in Hready
  end;
  try match goal with
  | H : rat_ellipse_conic_raw_c_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hready := fresh "Hready_raw_c" in
      pose proof H as Hready;
      unfold rat_ellipse_conic_raw_c_ready_Z in Hready;
      ellipse_unfold_low_ready_in Hready
  end;
  try match goal with
  | H : rat_ellipse_conic_raw_e_right_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hready := fresh "Hready_raw_e_right" in
      pose proof H as Hready;
      unfold rat_ellipse_conic_raw_e_right_ready_Z in Hready;
      ellipse_unfold_low_ready_in Hready
  end;
  try match goal with
  | H : rat_ellipse_conic_raw_e_add_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hready := fresh "Hready_raw_e_add" in
      pose proof H as Hready;
      unfold rat_ellipse_conic_raw_e_add_ready_Z in Hready;
      ellipse_unfold_low_ready_in Hready
  end;
  try match goal with
  | H : rat_ellipse_conic_raw_f_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let Hready := fresh "Hready_raw_f" in
      pose proof H as Hready;
      unfold rat_ellipse_conic_raw_f_ready_Z in Hready;
      ellipse_unfold_low_ready_in Hready
  end;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end.

Ltac ellipse_solve_prop_atom :=
  first [ assumption | lia ].

Ltac ellipse_solve_pure_entail :=
  hnf; intros;
  ellipse_prepare_ready_hyps;
  ellipse_split_andp;
  apply derivable1s_coq_prop_r;
  ellipse_solve_prop_atom.

Ltac ellipse_unpack_stage_ready_hyps :=
  repeat match goal with
  | H : rat_ellipse_param_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_ellipse_param_call_ready_Z in H
  | H : rat_ellipse_param_after_t2_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_ellipse_param_after_t2_ready_Z in H
  | H : rat_ellipse_missed_point_call_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_ellipse_missed_point_call_ready_Z in H
  | H : rat_ellipse_conic_raw_d_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_ellipse_conic_raw_d_ready_Z in H
  | H : rat_ellipse_conic_raw_c_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_ellipse_conic_raw_c_ready_Z in H
  | H : rat_ellipse_conic_raw_e_right_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_ellipse_conic_raw_e_right_ready_Z in H
  | H : rat_ellipse_conic_raw_e_add_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_ellipse_conic_raw_e_add_ready_Z in H
  | H : rat_ellipse_conic_raw_f_ready_Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_ellipse_conic_raw_f_ready_Z in H
  | H : _ /\ _ |- _ => destruct H
  end.

Ltac ellipse_solve_one_pure_assert :=
  apply derivable1s_coq_prop_r;
  ellipse_unpack_stage_ready_hyps;
  first [ assumption | lia ].

Ltac ellipse_solve_top_pure_asserts :=
  tryif ellipse_solve_one_pure_assert then idtac else
    (apply _derivable1_andp_intros;
     [ ellipse_solve_top_pure_asserts | ellipse_solve_top_pure_asserts ]).

Ltac ellipse_solve_right_ready_pure :=
  right;
  hnf; intros;
  ellipse_solve_top_pure_asserts.

Ltac ellipse_solve_left_ready_pure :=
  left;
  hnf; intros;
  ellipse_solve_top_pure_asserts.

Ltac ellipse_solve_ready_pure :=
  first [ ellipse_solve_left_ready_pure | ellipse_solve_right_ready_pure ].

Ltac ellipse_solve_left_pure :=
  left; ellipse_solve_pure_entail.

Ltac ellipse_solve_right_pure :=
  right; ellipse_solve_pure_entail.

Lemma rat_poly_store_value_exists_to_exists_Z :
  forall p num_deg den_deg num den,
    rat_poly_store_value_exists_Z p num_deg den_deg num den |--
    rat_poly_store_exists_Z p.
Proof.
  intros.
  unfold rat_poly_store_value_exists_Z, rat_poly_store_exists_Z.
  Intros num_ptr den_ptr.
  Exists num_ptr den_ptr num_deg den_deg num den.
  cancel.
Qed.

Lemma rat_ellipse_param_out_undef_pack_Z :
  forall (ws : addr) x_num_cap x_den_cap y_num_cap y_den_cap,
    rat_poly_undef_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "x"))
      x_num_cap x_den_cap **
    rat_poly_undef_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "y"))
      y_num_cap y_den_cap |--
    rat_point_undef_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ "out"))
      x_num_cap x_den_cap y_num_cap y_den_cap.
Proof.
  intros.
  unfold rat_poly_undef_exists_Z, rat_point_undef_exists_Z.
  Intros x_num_ptr x_den_ptr old_x_num_deg old_x_den_deg.
  Intros y_num_ptr y_den_ptr old_y_num_deg old_y_den_deg.
  Exists x_num_ptr x_den_ptr y_num_ptr y_den_ptr
    old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg.
  unfold rat_point_store_undef_Z.
  csimpl.
  cancel.
Qed.

Lemma rat_ellipse_param_out_store_pack_Z :
  forall ws x_num_ptr x_den_ptr y_num_ptr y_den_ptr
         x_num_deg x_den_deg y_num_deg y_den_deg
         x_num x_den y_num y_den,
    rat_poly_store_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "x"))
      x_num_ptr x_den_ptr x_num_deg x_den_deg x_num x_den **
    rat_poly_store_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "y"))
      y_num_ptr y_den_ptr y_num_deg y_den_deg y_num y_den |--
    rat_point_store_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ "out"))
      x_num_ptr x_den_ptr y_num_ptr y_den_ptr
      x_num_deg x_den_deg y_num_deg y_den_deg
      x_num x_den y_num y_den.
Proof.
  intros.
  unfold rat_point_store_Z.
  repeat rewrite addr_of_arrow_field.
  setoid_rewrite eval_addr.
  cancel.
Qed.

Lemma rat_ellipse_missed_out_undef_pack_Z :
  forall (ws : addr) x_num_cap x_den_cap y_num_cap y_den_cap,
    rat_poly_undef_exists_Z
      (&(ws # "rat_ellipse_missed_point_workspace" ->ₛ "out" .ₛ "x"))
      x_num_cap x_den_cap **
    rat_poly_undef_exists_Z
      (&(ws # "rat_ellipse_missed_point_workspace" ->ₛ "out" .ₛ "y"))
      y_num_cap y_den_cap |--
    rat_point_undef_exists_Z
      (&(ws # "rat_ellipse_missed_point_workspace" ->ₛ "out"))
      x_num_cap x_den_cap y_num_cap y_den_cap.
Proof.
  intros.
  unfold rat_poly_undef_exists_Z, rat_point_undef_exists_Z.
  Intros x_num_ptr x_den_ptr old_x_num_deg old_x_den_deg.
  Intros y_num_ptr y_den_ptr old_y_num_deg old_y_den_deg.
  Exists x_num_ptr x_den_ptr y_num_ptr y_den_ptr
    old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg.
  unfold rat_point_store_undef_Z.
  csimpl.
  cancel.
Qed.

Lemma rat_ellipse_missed_out_store_pack_Z :
  forall ws x_num_ptr x_den_ptr y_num_ptr y_den_ptr
         x_num_deg x_den_deg y_num_deg y_den_deg
         x_num x_den y_num y_den,
    rat_poly_store_Z
      (&(ws # "rat_ellipse_missed_point_workspace" ->ₛ "out" .ₛ "x"))
      x_num_ptr x_den_ptr x_num_deg x_den_deg x_num x_den **
    rat_poly_store_Z
      (&(ws # "rat_ellipse_missed_point_workspace" ->ₛ "out" .ₛ "y"))
      y_num_ptr y_den_ptr y_num_deg y_den_deg y_num y_den |--
    rat_point_store_Z
      (&(ws # "rat_ellipse_missed_point_workspace" ->ₛ "out"))
      x_num_ptr x_den_ptr y_num_ptr y_den_ptr
      x_num_deg x_den_deg y_num_deg y_den_deg
      x_num x_den y_num y_den.
Proof.
  intros.
  unfold rat_point_store_Z.
  repeat rewrite addr_of_arrow_field.
  setoid_rewrite eval_addr.
  cancel.
Qed.





