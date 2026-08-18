Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Lia.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import poly_arith_pure.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_core_abs_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.

Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.

Record rat_point_val := mk_rat_point_val {
  rpt_x : rat_poly_val;
  rpt_y : rat_poly_val
}.

Record rat_line_val := mk_rat_line_val {
  rlv_A : rat_poly_val;
  rlv_B : rat_poly_val;
  rlv_C : rat_poly_val
}.


Record rat_line_from_points_workspace_val := mk_rat_line_from_points_workspace_val {
  rlfp_c_left : rat_poly_val;
  rlfp_c_right : rat_poly_val;
  rlfp_A_ws : rat_poly_workspace_val;
  rlfp_B_ws : rat_poly_workspace_val;
  rlfp_C_ws : rat_poly_workspace_val
}.

Record rat_line_point_slope_raw_workspace_val := mk_rat_line_point_slope_raw_workspace_val {
  rlps_kx : rat_poly_val;
  rlps_C_ws : rat_poly_workspace_val
}.

Record rat_line_point_slope_workspace_val := mk_rat_line_point_slope_workspace_val {
  rlpsw_minus_one : rat_poly_val;
  rlpsw_raw_ws : rat_line_point_slope_raw_workspace_val
}.

Record rat_point_line_distance2_workspace_val := mk_rat_point_line_distance2_workspace_val {
  rpld2_ax : rat_poly_val;
  rpld2_by : rat_poly_val;
  rpld2_eval_sum : rat_poly_val;
  rpld2_eval : rat_poly_val;
  rpld2_eval2 : rat_poly_val;
  rpld2_A2 : rat_poly_val;
  rpld2_B2 : rat_poly_val;
  rpld2_norm2 : rat_poly_val;
  rpld2_eval_sum_ws : rat_poly_workspace_val;
  rpld2_eval_ws : rat_poly_workspace_val;
  rpld2_norm_ws : rat_poly_workspace_val
}.

Record rat_parallel_line_distance2_workspace_val := mk_rat_parallel_line_distance2_workspace_val {
  rplld2_c1a2 : rat_poly_val;
  rplld2_c2a1 : rat_poly_val;
  rplld2_u : rat_poly_val;
  rplld2_c1b2 : rat_poly_val;
  rplld2_c2b1 : rat_poly_val;
  rplld2_v : rat_poly_val;
  rplld2_u2 : rat_poly_val;
  rplld2_v2 : rat_poly_val;
  rplld2_numerator : rat_poly_val;
  rplld2_A1_2 : rat_poly_val;
  rplld2_B1_2 : rat_poly_val;
  rplld2_norm1 : rat_poly_val;
  rplld2_A2_2 : rat_poly_val;
  rplld2_B2_2 : rat_poly_val;
  rplld2_norm2 : rat_poly_val;
  rplld2_denominator : rat_poly_val;
  rplld2_u_ws : rat_poly_workspace_val;
  rplld2_v_ws : rat_poly_workspace_val;
  rplld2_numerator_ws : rat_poly_workspace_val;
  rplld2_norm1_ws : rat_poly_workspace_val;
  rplld2_norm2_ws : rat_poly_workspace_val
}.

Definition rat_point_store_Z (p : addr) (pt : rat_point_val) : Assertion :=
  rat_poly_store_Z (&(p # "rat_point" ->ₛ "x")) (rpt_x pt) **
  rat_poly_store_Z (&(p # "rat_point" ->ₛ "y")) (rpt_y pt).

Definition rat_line_store_Z (p : addr) (l : rat_line_val) : Assertion :=
  rat_poly_store_Z (&(p # "rat_line" ->ₛ "A")) (rlv_A l) **
  rat_poly_store_Z (&(p # "rat_line" ->ₛ "B")) (rlv_B l) **
  rat_poly_store_Z (&(p # "rat_line" ->ₛ "C")) (rlv_C l).

Definition rat_point_store_undef_Z (p : addr) : Assertion :=
  rat_poly_store_undef_Z (&(p # "rat_point" ->ₛ "x")) **
  rat_poly_store_undef_Z (&(p # "rat_point" ->ₛ "y")).

Definition rat_line_store_undef_Z (p : addr) : Assertion :=
  rat_poly_store_undef_Z (&(p # "rat_line" ->ₛ "A")) **
  rat_poly_store_undef_Z (&(p # "rat_line" ->ₛ "B")) **
  rat_poly_store_undef_Z (&(p # "rat_line" ->ₛ "C")).

Lemma rat_point_store_Z_from_yx : forall p pt,
  rat_poly_store_Z (&(p # "rat_point" ->ₛ "y")) (rpt_y pt) **
  rat_poly_store_Z (&(p # "rat_point" ->ₛ "x")) (rpt_x pt)
  |-- rat_point_store_Z p pt.
Proof.
  intros.
  unfold rat_point_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_line_store_Z_from_cba : forall p l,
  rat_poly_store_Z (&(p # "rat_line" ->ₛ "C")) (rlv_C l) **
  rat_poly_store_Z (&(p # "rat_line" ->ₛ "B")) (rlv_B l) **
  rat_poly_store_Z (&(p # "rat_line" ->ₛ "A")) (rlv_A l)
  |-- rat_line_store_Z p l.
Proof.
  intros.
  unfold rat_line_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_line_store_Z_to_cba : forall p l,
  rat_line_store_Z p l
  |-- rat_poly_store_Z (&(p # "rat_line" ->ₛ "C")) (rlv_C l) **
      rat_poly_store_Z (&(p # "rat_line" ->ₛ "B")) (rlv_B l) **
      rat_poly_store_Z (&(p # "rat_line" ->ₛ "A")) (rlv_A l).
Proof.
  intros.
  unfold rat_line_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_two_lines_pack_ab_tail_Z :
  forall l2_pre l1_pre l2v l1v (P Q T : Assertion),
    rat_poly_store_Z (&(l2_pre # "rat_line" ->ₛ "A")) (rlv_A l2v) **
    rat_poly_store_Z (&(l1_pre # "rat_line" ->ₛ "B")) (rlv_B l1v) **
    P **
    rat_poly_store_Z (&(l1_pre # "rat_line" ->ₛ "A")) (rlv_A l1v) **
    rat_poly_store_Z (&(l2_pre # "rat_line" ->ₛ "B")) (rlv_B l2v) **
    Q **
    T **
    rat_poly_store_Z (&(l2_pre # "rat_line" ->ₛ "C")) (rlv_C l2v) **
    rat_poly_store_Z (&(l1_pre # "rat_line" ->ₛ "C")) (rlv_C l1v)
    |-- rat_line_store_Z l2_pre l2v **
        rat_line_store_Z l1_pre l1v **
        Q ** P ** T.
Proof.
  intros.
  unfold rat_line_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_two_lines_pack_bc_head_Z :
  forall l2_pre l1_pre l2v l1v (P Q T : Assertion),
    rat_poly_store_Z (&(l2_pre # "rat_line" ->ₛ "B")) (rlv_B l2v) **
    rat_poly_store_Z (&(l1_pre # "rat_line" ->ₛ "C")) (rlv_C l1v) **
    P **
    rat_poly_store_Z (&(l1_pre # "rat_line" ->ₛ "B")) (rlv_B l1v) **
    rat_poly_store_Z (&(l2_pre # "rat_line" ->ₛ "C")) (rlv_C l2v) **
    Q **
    rat_poly_store_Z (&(l2_pre # "rat_line" ->ₛ "A")) (rlv_A l2v) **
    rat_poly_store_Z (&(l1_pre # "rat_line" ->ₛ "A")) (rlv_A l1v) **
    T
    |-- rat_line_store_Z l2_pre l2v **
        rat_line_store_Z l1_pre l1v **
        Q ** P ** T.
Proof.
  intros.
  unfold rat_line_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_two_lines_pack_ca_head_Z :
  forall l2_pre l1_pre l2v l1v (P Q T : Assertion),
    rat_poly_store_Z (&(l2_pre # "rat_line" ->ₛ "C")) (rlv_C l2v) **
    rat_poly_store_Z (&(l1_pre # "rat_line" ->ₛ "A")) (rlv_A l1v) **
    P **
    rat_poly_store_Z (&(l1_pre # "rat_line" ->ₛ "C")) (rlv_C l1v) **
    rat_poly_store_Z (&(l2_pre # "rat_line" ->ₛ "A")) (rlv_A l2v) **
    Q **
    rat_poly_store_Z (&(l2_pre # "rat_line" ->ₛ "B")) (rlv_B l2v) **
    rat_poly_store_Z (&(l1_pre # "rat_line" ->ₛ "B")) (rlv_B l1v) **
    T
    |-- rat_line_store_Z l2_pre l2v **
        rat_line_store_Z l1_pre l1v **
        Q ** P ** T.
Proof.
  intros.
  unfold rat_line_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Definition rat_point_from_coords_output_Z
  (p : addr)
  (x y : rat_poly_val) : Assertion :=
  rat_point_store_undef_Z p.

Definition rat_point_from_coords_val_Z
  (x y : rat_poly_val) : rat_point_val :=
  mk_rat_point_val (rat_poly_copy_val_Z x) (rat_poly_copy_val_Z y).

Definition rat_point_from_coords_spec_Z
  (x y : rat_poly_val) (r : rat_point_val) : Prop :=
  r = rat_point_from_coords_val_Z x y.

Definition rat_line_from_coeffs_output_Z
  (p : addr)
  (A B C : rat_poly_val) : Assertion :=
  rat_line_store_undef_Z p.

Definition rat_line_from_coeffs_val_Z
  (A B C : rat_poly_val) : rat_line_val :=
  mk_rat_line_val
    (rat_poly_copy_val_Z A)
    (rat_poly_copy_val_Z B)
    (rat_poly_copy_val_Z C).

Definition rat_line_from_coeffs_spec_Z
  (A B C : rat_poly_val) (r : rat_line_val) : Prop :=
  r = rat_line_from_coeffs_val_Z A B C.

Definition rat_line_from_points_A_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_y p1) (rpt_y p2).

Definition rat_line_from_points_B_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_x p2) (rpt_x p1).

Definition rat_line_from_points_c_left_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpt_x p1) (rpt_y p2).

Definition rat_line_from_points_c_right_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpt_x p2) (rpt_y p1).

Definition rat_line_from_points_C_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_line_from_points_c_left_val_Z p1 p2)
    (rat_line_from_points_c_right_val_Z p1 p2).

Definition rat_line_from_points_val_Z (p1 p2 : rat_point_val) : rat_line_val :=
  mk_rat_line_val
    (rat_line_from_points_A_val_Z p1 p2)
    (rat_line_from_points_B_val_Z p1 p2)
    (rat_line_from_points_C_val_Z p1 p2).

Definition rat_line_from_points_guard_Z (p1 p2 : rat_point_val) : Prop :=
  rat_poly_sub_guard_Z (rpt_y p1) (rpt_y p2) /\
  rat_poly_sub_guard_Z (rpt_x p2) (rpt_x p1) /\
  rat_poly_mul_guard_Z (rpt_x p1) (rpt_y p2) /\
  rat_poly_mul_guard_Z (rpt_x p2) (rpt_y p1) /\
  rat_poly_sub_guard_Z
    (rat_line_from_points_c_left_val_Z p1 p2)
    (rat_line_from_points_c_right_val_Z p1 p2).

Definition rat_line_from_points_output_Z
  (p : addr) (p1 p2 : rat_point_val) : Assertion :=
  rat_line_store_undef_Z p.

Definition rat_line_from_points_workspace_undef_Z
  (ws : addr) : Assertion :=
  rat_poly_workspace_undef_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "A_ws")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "B_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "c_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "c_right")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "C_ws")).

Definition rat_line_from_points_workspace_result_Z
  (ws : addr) (p1 p2 : rat_point_val) : Assertion :=
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_from_points_workspace" ->ₛ "A_ws"))
    (rpt_y p1)
    (rpt_y p2) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_from_points_workspace" ->ₛ "B_ws"))
    (rpt_x p2)
    (rpt_x p1) **
  rat_poly_store_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "c_left"))
    (rat_line_from_points_c_left_val_Z p1 p2) **
  rat_poly_store_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "c_right"))
    (rat_line_from_points_c_right_val_Z p1 p2) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_from_points_workspace" ->ₛ "C_ws"))
    (rat_line_from_points_c_left_val_Z p1 p2)
    (rat_line_from_points_c_right_val_Z p1 p2).

Definition rat_line_from_points_workspace_Z
  (ws : addr) (p1 p2 : rat_point_val) : Assertion :=
  rat_line_from_points_workspace_undef_Z ws.

Definition rat_line_from_points_workspace_store_Z
  (ws : addr) (p1 p2 : rat_point_val) : Assertion :=
  rat_line_from_points_workspace_result_Z ws p1 p2.


Definition rat_line_from_points_spec_Z
  (p1 p2 : rat_point_val) (r : rat_line_val) : Prop :=
  r = rat_line_from_points_val_Z p1 p2.

Definition rat_line_from_points_before_C_frame_Z
  (ws l p1_addr p2_addr : addr)
  (p1 p2 : rat_point_val) : Assertion :=
  “ rat_line_from_points_guard_Z p1 p2 ” &&
  rat_point_store_Z p1_addr p1 **
  rat_point_store_Z p2_addr p2 **
  rat_poly_store_Z (&(l # "rat_line" ->ₛ "A"))
    (rat_line_from_points_A_val_Z p1 p2) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_from_points_workspace" ->ₛ "A_ws"))
    (rpt_y p1)
    (rpt_y p2) **
  rat_poly_store_Z (&(l # "rat_line" ->ₛ "B"))
    (rat_line_from_points_B_val_Z p1 p2) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_from_points_workspace" ->ₛ "B_ws"))
    (rpt_x p2)
    (rpt_x p1) **
  rat_poly_store_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "c_left"))
    (rat_line_from_points_c_left_val_Z p1 p2) **
  rat_poly_store_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "c_right"))
    (rat_line_from_points_c_right_val_Z p1 p2) **
  rat_poly_store_undef_Z (&(l # "rat_line" ->ₛ "C")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_from_points_workspace" ->ₛ "C_ws")).

Definition rat_line_minus_one_spec_Z (minus_one : rat_poly_val) : Prop :=
  minus_one = rat_poly_from_arrays_val_Z ((-1) :: nil) (1 :: nil).

Definition rat_line_minus_one_val_Z : rat_poly_val :=
  rat_poly_from_arrays_val_Z ((-1) :: nil) (1 :: nil).

Definition rat_line_point_slope_raw_kx_val_Z
  (p : rat_point_val) (slope : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z slope (rpt_x p).

Definition rat_line_point_slope_raw_C_val_Z
  (p : rat_point_val) (slope : rat_poly_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rpt_y p)
    (rat_line_point_slope_raw_kx_val_Z p slope).

Definition rat_line_point_slope_raw_val_Z
  (p : rat_point_val) (slope minus_one : rat_poly_val) : rat_line_val :=
  mk_rat_line_val
    (rat_poly_copy_val_Z slope)
    (rat_poly_copy_val_Z minus_one)
    (rat_line_point_slope_raw_C_val_Z p slope).

Definition rat_line_point_slope_raw_guard_Z
  (p : rat_point_val) (slope minus_one : rat_poly_val) : Prop :=
  rat_line_minus_one_spec_Z minus_one /\
  rat_poly_mul_guard_Z slope (rpt_x p) /\
  rat_poly_sub_guard_Z
    (rpt_y p)
    (rat_line_point_slope_raw_kx_val_Z p slope).

Definition rat_line_point_slope_raw_output_Z
  (l : addr)
  (p : rat_point_val) (slope minus_one : rat_poly_val) : Assertion :=
  rat_line_store_undef_Z l.

Definition rat_line_point_slope_raw_workspace_Z
  (ws : addr)
  (p : rat_point_val) (slope : rat_poly_val) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_line_point_slope_raw_workspace" ->ₛ "kx")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws")).

Definition rat_line_point_slope_raw_workspace_store_Z
  (ws : addr)
  (p : rat_point_val) (slope : rat_poly_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_line_point_slope_raw_workspace" ->ₛ "kx"))
    (rat_line_point_slope_raw_kx_val_Z p slope) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws"))
    (rpt_y p)
    (rat_line_point_slope_raw_kx_val_Z p slope).

Definition rat_line_point_slope_raw_before_C_frame_Z
  (ws l p_addr slope_addr minus_one_addr : addr)
  (p : rat_point_val) (slope minus_one : rat_poly_val) : Assertion :=
  “ rat_line_point_slope_raw_guard_Z p slope minus_one ” &&
  rat_point_store_Z p_addr p **
  rat_poly_store_Z slope_addr slope **
  rat_poly_store_Z minus_one_addr minus_one **
  rat_poly_store_Z (&(l # "rat_line" ->ₛ "A"))
    (rat_poly_copy_val_Z slope) **
  rat_poly_store_Z (&(l # "rat_line" ->ₛ "B"))
    (rat_poly_copy_val_Z minus_one) **
  rat_poly_store_Z (&(ws # "rat_line_point_slope_raw_workspace" ->ₛ "kx"))
    (rat_line_point_slope_raw_kx_val_Z p slope) **
  rat_poly_store_undef_Z (&(l # "rat_line" ->ₛ "C")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws")).

Definition rat_line_point_slope_raw_spec_Z
  (p : rat_point_val) (slope minus_one : rat_poly_val)
  (r : rat_line_val) : Prop :=
  rat_line_minus_one_spec_Z minus_one /\
  r = rat_line_point_slope_raw_val_Z p slope minus_one.

Definition rat_line_point_slope_guard_Z
  (p : rat_point_val) (slope : rat_poly_val) : Prop :=
  exists minus_one : rat_poly_val,
    rat_line_point_slope_raw_guard_Z p slope minus_one.

Definition rat_line_point_slope_output_Z
  (l : addr)
  (p : rat_point_val) (slope : rat_poly_val) : Assertion :=
  rat_line_store_undef_Z l.

Definition rat_line_point_slope_workspace_Z
  (ws : addr)
  (p : rat_point_val) (slope : rat_poly_val) : Assertion :=
  EX minus_one : rat_poly_val,
    “ rat_line_minus_one_spec_Z minus_one ” &&
  rat_poly_store_Z (&(ws # "rat_line_point_slope_workspace" ->ₛ "minus_one"))
      minus_one **
  rat_line_point_slope_raw_workspace_Z
    (&(ws # "rat_line_point_slope_workspace" ->ₛ "raw_ws"))
    p
    slope.

Definition rat_line_point_slope_workspace_store_Z
  (ws : addr)
  (p : rat_point_val) (slope : rat_poly_val) : Assertion :=
  EX minus_one : rat_poly_val,
    “ rat_line_minus_one_spec_Z minus_one ” &&
  rat_poly_store_Z (&(ws # "rat_line_point_slope_workspace" ->ₛ "minus_one"))
      minus_one **
  rat_line_point_slope_raw_workspace_store_Z
    (&(ws # "rat_line_point_slope_workspace" ->ₛ "raw_ws"))
    p
    slope.

Definition rat_line_point_slope_val_Z
  (p : rat_point_val) (slope : rat_poly_val) : rat_line_val :=
  rat_line_point_slope_raw_val_Z p slope rat_line_minus_one_val_Z.

Definition rat_line_point_slope_spec_Z
  (p : rat_point_val) (slope : rat_poly_val)
  (r : rat_line_val) : Prop :=
  r = rat_line_point_slope_val_Z p slope.

Definition rat_line_intersection_det_left_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l1) (rlv_B l2).

Definition rat_line_intersection_det_right_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l2) (rlv_B l1).

Definition rat_line_intersection_det_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_line_intersection_det_left_val_Z l1 l2)
    (rat_line_intersection_det_right_val_Z l1 l2).

Definition rat_line_intersection_x_left_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_B l1) (rlv_C l2).

Definition rat_line_intersection_x_right_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_B l2) (rlv_C l1).

Definition rat_line_intersection_x_num_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_line_intersection_x_left_val_Z l1 l2)
    (rat_line_intersection_x_right_val_Z l1 l2).

Definition rat_line_intersection_y_left_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_C l1) (rlv_A l2).

Definition rat_line_intersection_y_right_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_C l2) (rlv_A l1).

Definition rat_line_intersection_y_num_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_line_intersection_y_left_val_Z l1 l2)
    (rat_line_intersection_y_right_val_Z l1 l2).

Definition rat_line_intersection_val_Z (l1 l2 : rat_line_val) : rat_point_val :=
  mk_rat_point_val
    (rat_poly_div_val_Z
      (rat_line_intersection_x_num_val_Z l1 l2)
      (rat_line_intersection_det_val_Z l1 l2))
    (rat_poly_div_val_Z
      (rat_line_intersection_y_num_val_Z l1 l2)
      (rat_line_intersection_det_val_Z l1 l2)).

Definition rat_line_intersection_guard_Z (l1 l2 : rat_line_val) : Prop :=
  rat_poly_mul_guard_Z (rlv_A l1) (rlv_B l2) /\
  rat_poly_mul_guard_Z (rlv_A l2) (rlv_B l1) /\
  rat_poly_sub_guard_Z
    (rat_line_intersection_det_left_val_Z l1 l2)
    (rat_line_intersection_det_right_val_Z l1 l2) /\
  rat_poly_mul_guard_Z (rlv_B l1) (rlv_C l2) /\
  rat_poly_mul_guard_Z (rlv_B l2) (rlv_C l1) /\
  rat_poly_sub_guard_Z
    (rat_line_intersection_x_left_val_Z l1 l2)
    (rat_line_intersection_x_right_val_Z l1 l2) /\
  rat_poly_div_guard_Z
    (rat_line_intersection_x_num_val_Z l1 l2)
    (rat_line_intersection_det_val_Z l1 l2) /\
  rat_poly_mul_guard_Z (rlv_C l1) (rlv_A l2) /\
  rat_poly_mul_guard_Z (rlv_C l2) (rlv_A l1) /\
  rat_poly_sub_guard_Z
    (rat_line_intersection_y_left_val_Z l1 l2)
    (rat_line_intersection_y_right_val_Z l1 l2) /\
  rat_poly_div_guard_Z
    (rat_line_intersection_y_num_val_Z l1 l2)
    (rat_line_intersection_det_val_Z l1 l2) /\
  poly_nonzero_Z (rpv_num (rat_line_intersection_det_val_Z l1 l2)).

Definition rat_line_intersection_workspace_Z
  (ws : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_num")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_num")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_ws")).

Definition rat_line_intersection_before_det_frame_Z
  (ws out l1_addr l2_addr : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  “ rat_line_intersection_guard_Z l1 l2 ” &&
  rat_line_store_Z l1_addr l1 **
  rat_line_store_Z l2_addr l2 **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_left"))
    (rat_line_intersection_det_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_right"))
    (rat_line_intersection_det_right_val_Z l1 l2) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_num")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_num")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_ws")) **
  rat_point_store_undef_Z out.

Definition rat_line_intersection_before_x_num_frame_Z
  (ws out l1_addr l2_addr : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  “ rat_line_intersection_guard_Z l1 l2 ” &&
  rat_line_store_Z l1_addr l1 **
  rat_line_store_Z l2_addr l2 **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_left"))
    (rat_line_intersection_det_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_right"))
    (rat_line_intersection_det_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det"))
    (rat_line_intersection_det_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_ws")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_left"))
    (rat_line_intersection_x_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_right"))
    (rat_line_intersection_x_right_val_Z l1 l2) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_num")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_num")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_ws")) **
  rat_point_store_undef_Z out.

Definition rat_line_intersection_before_x_div_frame_Z
  (ws out l1_addr l2_addr : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  “ rat_line_intersection_guard_Z l1 l2 ” &&
  rat_line_store_Z l1_addr l1 **
  rat_line_store_Z l2_addr l2 **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_left"))
    (rat_line_intersection_det_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_right"))
    (rat_line_intersection_det_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det"))
    (rat_line_intersection_det_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_ws")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_left"))
    (rat_line_intersection_x_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_right"))
    (rat_line_intersection_x_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_num"))
    (rat_line_intersection_x_num_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_num")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_ws")) **
  rat_point_store_undef_Z out.

Definition rat_line_intersection_before_y_num_frame_Z
  (ws out l1_addr l2_addr : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  “ rat_line_intersection_guard_Z l1 l2 ” &&
  rat_line_store_Z l1_addr l1 **
  rat_line_store_Z l2_addr l2 **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "x"))
    (rpt_x (rat_line_intersection_val_Z l1 l2)) **
  rat_poly_store_undef_Z (&(out # "rat_point" ->ₛ "y")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_left"))
    (rat_line_intersection_det_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_right"))
    (rat_line_intersection_det_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det"))
    (rat_line_intersection_det_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_ws")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_left"))
    (rat_line_intersection_x_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_right"))
    (rat_line_intersection_x_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_num"))
    (rat_line_intersection_x_num_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_ws")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_left"))
    (rat_line_intersection_y_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_right"))
    (rat_line_intersection_y_right_val_Z l1 l2) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_num")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_ws")).

Definition rat_line_intersection_before_y_div_frame_Z
  (ws out l1_addr l2_addr : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  “ rat_line_intersection_guard_Z l1 l2 ” &&
  rat_line_store_Z l1_addr l1 **
  rat_line_store_Z l2_addr l2 **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "x"))
    (rpt_x (rat_line_intersection_val_Z l1 l2)) **
  rat_poly_store_undef_Z (&(out # "rat_point" ->ₛ "y")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_left"))
    (rat_line_intersection_det_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_right"))
    (rat_line_intersection_det_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det"))
    (rat_line_intersection_det_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_ws")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_left"))
    (rat_line_intersection_x_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_right"))
    (rat_line_intersection_x_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_num"))
    (rat_line_intersection_x_num_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_ws")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_left"))
    (rat_line_intersection_y_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_right"))
    (rat_line_intersection_y_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_num"))
    (rat_line_intersection_y_num_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_ws")).

Definition rat_line_intersection_workspace_store_Z
  (ws : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_left"))
    (rat_line_intersection_det_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_right"))
    (rat_line_intersection_det_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det"))
    (rat_line_intersection_det_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "det_ws")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_left"))
    (rat_line_intersection_x_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_right"))
    (rat_line_intersection_x_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_num"))
    (rat_line_intersection_x_num_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "x_ws")) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_left"))
    (rat_line_intersection_y_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_right"))
    (rat_line_intersection_y_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_num"))
    (rat_line_intersection_y_num_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "y_ws")).

Definition rat_line_intersection_repr_spec_R
  (l1 l2 : rat_line_val) (p : rat_point_val) : Prop :=
  rat_poly_div_spec_R
    (rat_line_intersection_x_num_val_Z l1 l2)
    (rat_line_intersection_det_val_Z l1 l2)
    (rpt_x p) /\
  rat_poly_div_spec_R
    (rat_line_intersection_y_num_val_Z l1 l2)
    (rat_line_intersection_det_val_Z l1 l2)
    (rpt_y p).

Definition rat_line_intersection_spec_R
  (l1 l2 : rat_line_val) (p : rat_point_val) : Prop :=
  rat_line_intersection_repr_spec_R l1 l2 p.

Definition rat_point_distance2_dx_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_x p1) (rpt_x p2).

Definition rat_point_distance2_dy_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_y p1) (rpt_y p2).

Definition rat_point_distance2_dx2_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_point_distance2_dx_val_Z p1 p2).

Definition rat_point_distance2_dy2_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_point_distance2_dy_val_Z p1 p2).

Definition rat_point_distance2_val_Z (p1 p2 : rat_point_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_point_distance2_dx2_val_Z p1 p2)
    (rat_point_distance2_dy2_val_Z p1 p2).

Definition rat_point_distance2_guard_Z (p1 p2 : rat_point_val) : Prop :=
  rat_poly_sub_guard_Z (rpt_x p1) (rpt_x p2) /\
  rat_poly_sub_guard_Z (rpt_y p1) (rpt_y p2) /\
  rat_poly_square_guard_Z (rat_point_distance2_dx_val_Z p1 p2) /\
  rat_poly_square_guard_Z (rat_point_distance2_dy_val_Z p1 p2) /\
  rat_poly_add_guard_Z
    (rat_point_distance2_dx2_val_Z p1 p2)
    (rat_point_distance2_dy2_val_Z p1 p2).

Definition rat_point_distance2_workspace_Z
  (ws : addr)
  (p1 p2 : rat_point_val) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "sum_ws")).

Definition rat_point_distance2_before_square_frame_Z
  (ws out p1_addr p2_addr : addr)
  (p1 p2 : rat_point_val) : Assertion :=
  “ rat_point_distance2_guard_Z p1 p2 ” &&
  rat_point_store_Z p1_addr p1 **
  rat_point_store_Z p2_addr p2 **
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx"))
    (rat_point_distance2_dx_val_Z p1 p2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx_ws")) **
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy"))
    (rat_point_distance2_dy_val_Z p1 p2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "sum_ws")) **
  rat_poly_store_undef_Z out.

Definition rat_point_distance2_before_sum_frame_Z
  (ws out p1_addr p2_addr : addr)
  (p1 p2 : rat_point_val) : Assertion :=
  “ rat_point_distance2_guard_Z p1 p2 ” &&
  rat_point_store_Z p1_addr p1 **
  rat_point_store_Z p2_addr p2 **
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx"))
    (rat_point_distance2_dx_val_Z p1 p2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx_ws")) **
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy"))
    (rat_point_distance2_dy_val_Z p1 p2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy_ws")) **
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx2"))
    (rat_point_distance2_dx2_val_Z p1 p2) **
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy2"))
    (rat_point_distance2_dy2_val_Z p1 p2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "sum_ws")) **
  rat_poly_store_undef_Z out.

Definition rat_point_distance2_workspace_store_Z
  (ws : addr)
  (p1 p2 : rat_point_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx"))
    (rat_point_distance2_dx_val_Z p1 p2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx_ws")) **
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy"))
    (rat_point_distance2_dy_val_Z p1 p2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy_ws")) **
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dx2"))
    (rat_point_distance2_dx2_val_Z p1 p2) **
  rat_poly_store_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "dy2"))
    (rat_point_distance2_dy2_val_Z p1 p2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_distance2_workspace" ->ₛ "sum_ws")).

Definition rat_point_distance2_repr_spec_R
  (p1 p2 : rat_point_val) (r : rat_poly_val) : Prop :=
  rat_poly_sub_spec_R (rpt_x p1) (rpt_x p2)
    (rat_point_distance2_dx_val_Z p1 p2) /\
  rat_poly_sub_spec_R (rpt_y p1) (rpt_y p2)
    (rat_point_distance2_dy_val_Z p1 p2) /\
  rat_poly_square_spec_R
    (rat_point_distance2_dx_val_Z p1 p2)
    (rat_point_distance2_dx2_val_Z p1 p2) /\
  rat_poly_square_spec_R
    (rat_point_distance2_dy_val_Z p1 p2)
    (rat_point_distance2_dy2_val_Z p1 p2) /\
  rat_poly_add_spec_R
    (rat_point_distance2_dx2_val_Z p1 p2)
    (rat_point_distance2_dy2_val_Z p1 p2)
    r.

Definition rat_point_distance2_spec_R
  (p1 p2 : rat_point_val) (r : rat_poly_val) : Prop :=
  rat_point_distance2_repr_spec_R p1 p2 r.

Definition rat_point_line_distance2_ax_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l) (rpt_x p).

Definition rat_point_line_distance2_by_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_B l) (rpt_y p).

Definition rat_point_line_distance2_eval_sum_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_point_line_distance2_ax_val_Z p l)
    (rat_point_line_distance2_by_val_Z p l).

Definition rat_point_line_distance2_eval_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_point_line_distance2_eval_sum_val_Z p l)
    (rlv_C l).

Definition rat_line_norm2_A2_val_Z (l : rat_line_val) : rat_poly_val :=
  rat_poly_square_val_Z (rlv_A l).

Definition rat_line_norm2_B2_val_Z (l : rat_line_val) : rat_poly_val :=
  rat_poly_square_val_Z (rlv_B l).

Definition rat_line_norm2_val_Z (l : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_line_norm2_A2_val_Z l)
    (rat_line_norm2_B2_val_Z l).

Definition rat_point_line_distance2_eval2_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_point_line_distance2_eval_val_Z p l).

Definition rat_point_line_distance2_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_div_val_Z
    (rat_point_line_distance2_eval2_val_Z p l)
    (rat_line_norm2_val_Z l).

Definition rat_point_line_distance2_guard_Z
  (p : rat_point_val) (l : rat_line_val) : Prop :=
  rat_poly_mul_guard_Z (rlv_A l) (rpt_x p) /\
  rat_poly_mul_guard_Z (rlv_B l) (rpt_y p) /\
  rat_poly_add_guard_Z
    (rat_point_line_distance2_ax_val_Z p l)
    (rat_point_line_distance2_by_val_Z p l) /\
  rat_poly_add_guard_Z
    (rat_point_line_distance2_eval_sum_val_Z p l)
    (rlv_C l) /\
  rat_poly_square_guard_Z (rat_point_line_distance2_eval_val_Z p l) /\
  rat_poly_square_guard_Z (rlv_A l) /\
  rat_poly_square_guard_Z (rlv_B l) /\
  rat_poly_add_guard_Z
    (rat_line_norm2_A2_val_Z l)
    (rat_line_norm2_B2_val_Z l) /\
  rat_poly_div_guard_Z
    (rat_point_line_distance2_eval2_val_Z p l)
    (rat_line_norm2_val_Z l) /\
  poly_nonzero_Z (rpv_num (rat_line_norm2_val_Z l)).

Definition rat_point_line_distance2_workspace_Z
  (ws : addr) (p : rat_point_val) (l : rat_line_val) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "ax")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "by")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "A2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "B2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm_ws")).

Definition rat_point_line_distance2_before_eval_sum_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_point_line_distance2_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "ax"))
    (rat_point_line_distance2_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "by"))
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "A2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "B2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm_ws")) **
  rat_poly_store_undef_Z out.

Definition rat_point_line_distance2_before_eval_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_point_line_distance2_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "ax"))
    (rat_point_line_distance2_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "ax"))
    (rat_point_line_distance2_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "by"))
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum"))
    (rat_point_line_distance2_eval_sum_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws"))
    (rat_point_line_distance2_ax_val_Z p l)
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "A2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "B2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm_ws")) **
  rat_poly_store_undef_Z out.

Definition rat_point_line_distance2_before_norm_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_point_line_distance2_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "ax"))
    (rat_point_line_distance2_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "by"))
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum"))
    (rat_point_line_distance2_eval_sum_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws"))
    (rat_point_line_distance2_ax_val_Z p l)
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval"))
    (rat_point_line_distance2_eval_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_ws"))
    (rat_point_line_distance2_eval_sum_val_Z p l)
    (rlv_C l) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "A2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "B2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm_ws")) **
  rat_poly_store_undef_Z out.

Definition rat_point_line_distance2_before_square_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_point_line_distance2_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "ax"))
    (rat_point_line_distance2_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "by"))
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum"))
    (rat_point_line_distance2_eval_sum_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws"))
    (rat_point_line_distance2_ax_val_Z p l)
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval"))
    (rat_point_line_distance2_eval_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_ws"))
    (rat_point_line_distance2_eval_sum_val_Z p l)
    (rlv_C l) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "A2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "B2")) **
  rat_poly_store_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm_ws")) **
  rat_poly_store_undef_Z out.

Definition rat_point_line_distance2_before_div_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_point_line_distance2_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "ax"))
    (rat_point_line_distance2_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "by"))
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum"))
    (rat_point_line_distance2_eval_sum_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws"))
    (rat_point_line_distance2_ax_val_Z p l)
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval"))
    (rat_point_line_distance2_eval_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_ws"))
    (rat_point_line_distance2_eval_sum_val_Z p l)
    (rlv_C l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval2"))
    (rat_point_line_distance2_eval2_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "A2"))
    (rat_line_norm2_A2_val_Z l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "B2"))
    (rat_line_norm2_B2_val_Z l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm2"))
    (rat_line_norm2_val_Z l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm_ws"))
    (rat_line_norm2_A2_val_Z l)
    (rat_line_norm2_B2_val_Z l) **
  rat_poly_store_undef_Z out.

Definition rat_point_line_distance2_workspace_store_Z
  (ws : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "ax"))
    (rat_point_line_distance2_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "by"))
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum"))
    (rat_point_line_distance2_eval_sum_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws"))
    (rat_point_line_distance2_ax_val_Z p l)
    (rat_point_line_distance2_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval"))
    (rat_point_line_distance2_eval_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval_ws"))
    (rat_point_line_distance2_eval_sum_val_Z p l)
    (rlv_C l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "eval2"))
    (rat_point_line_distance2_eval2_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "A2"))
    (rat_line_norm2_A2_val_Z l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "B2"))
    (rat_line_norm2_B2_val_Z l) **
  rat_poly_store_Z (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm2"))
    (rat_line_norm2_val_Z l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_point_line_distance2_workspace" ->ₛ "norm_ws"))
    (rat_line_norm2_A2_val_Z l)
    (rat_line_norm2_B2_val_Z l).

Definition rat_point_line_distance2_repr_spec_R
  (p : rat_point_val) (l : rat_line_val) (r : rat_poly_val) : Prop :=
  rat_poly_mul_spec_R (rlv_A l) (rpt_x p)
    (rat_point_line_distance2_ax_val_Z p l) /\
  rat_poly_mul_spec_R (rlv_B l) (rpt_y p)
    (rat_point_line_distance2_by_val_Z p l) /\
  rat_poly_add_spec_R
    (rat_point_line_distance2_ax_val_Z p l)
    (rat_point_line_distance2_by_val_Z p l)
    (rat_point_line_distance2_eval_sum_val_Z p l) /\
  rat_poly_add_spec_R
    (rat_point_line_distance2_eval_sum_val_Z p l)
    (rlv_C l)
    (rat_point_line_distance2_eval_val_Z p l) /\
  rat_poly_square_spec_R
    (rat_point_line_distance2_eval_val_Z p l)
    (rat_point_line_distance2_eval2_val_Z p l) /\
  rat_poly_square_spec_R (rlv_A l) (rat_line_norm2_A2_val_Z l) /\
  rat_poly_square_spec_R (rlv_B l) (rat_line_norm2_B2_val_Z l) /\
  rat_poly_add_spec_R
    (rat_line_norm2_A2_val_Z l)
    (rat_line_norm2_B2_val_Z l)
    (rat_line_norm2_val_Z l) /\
  rat_poly_div_spec_R
    (rat_point_line_distance2_eval2_val_Z p l)
    (rat_line_norm2_val_Z l)
    r.

Definition rat_point_line_distance2_spec_R
  (p : rat_point_val) (l : rat_line_val) (r : rat_poly_val) : Prop :=
  rat_point_line_distance2_repr_spec_R p l r.

Definition rat_lines_parallel_geom (l1 l2 : rat_line_val) : Prop :=
  rat_poly_eq_spec_R
    (rat_poly_mul_val_Z (rlv_A l1) (rlv_B l2))
    (rat_poly_mul_val_Z (rlv_A l2) (rlv_B l1)).

Definition rat_lines_parallel_Z (l1 l2 : rat_line_val) : Prop :=
  rat_lines_parallel_geom l1 l2.

Definition rat_parallel_line_distance2_c1a2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_C l1) (rlv_A l2).

Definition rat_parallel_line_distance2_c2a1_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_C l2) (rlv_A l1).

Definition rat_parallel_line_distance2_u_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_parallel_line_distance2_c1a2_val_Z l1 l2)
    (rat_parallel_line_distance2_c2a1_val_Z l1 l2).

Definition rat_parallel_line_distance2_c1b2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_C l1) (rlv_B l2).

Definition rat_parallel_line_distance2_c2b1_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_C l2) (rlv_B l1).

Definition rat_parallel_line_distance2_v_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_parallel_line_distance2_c1b2_val_Z l1 l2)
    (rat_parallel_line_distance2_c2b1_val_Z l1 l2).

Definition rat_parallel_line_distance2_u2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_parallel_line_distance2_u_val_Z l1 l2).

Definition rat_parallel_line_distance2_v2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_parallel_line_distance2_v_val_Z l1 l2).

Definition rat_parallel_line_distance2_numerator_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_parallel_line_distance2_u2_val_Z l1 l2)
    (rat_parallel_line_distance2_v2_val_Z l1 l2).

Definition rat_parallel_line_distance2_A1_2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_square_val_Z (rlv_A l1).

Definition rat_parallel_line_distance2_B1_2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_square_val_Z (rlv_B l1).

Definition rat_parallel_line_distance2_norm1_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_parallel_line_distance2_A1_2_val_Z l1 l2)
    (rat_parallel_line_distance2_B1_2_val_Z l1 l2).

Definition rat_parallel_line_distance2_A2_2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_square_val_Z (rlv_A l2).

Definition rat_parallel_line_distance2_B2_2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_square_val_Z (rlv_B l2).

Definition rat_parallel_line_distance2_norm2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_parallel_line_distance2_A2_2_val_Z l1 l2)
    (rat_parallel_line_distance2_B2_2_val_Z l1 l2).

Definition rat_parallel_line_distance2_denominator_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_parallel_line_distance2_norm1_val_Z l1 l2)
    (rat_parallel_line_distance2_norm2_val_Z l1 l2).

Definition rat_parallel_line_distance2_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_div_val_Z
    (rat_parallel_line_distance2_numerator_val_Z l1 l2)
    (rat_parallel_line_distance2_denominator_val_Z l1 l2).

Definition rat_parallel_line_distance2_guard_Z
  (l1 l2 : rat_line_val) : Prop :=
  rat_lines_parallel_geom l1 l2 /\
  rat_poly_mul_guard_Z (rlv_C l1) (rlv_A l2) /\
  rat_poly_mul_guard_Z (rlv_C l2) (rlv_A l1) /\
  rat_poly_sub_guard_Z
    (rat_parallel_line_distance2_c1a2_val_Z l1 l2)
    (rat_parallel_line_distance2_c2a1_val_Z l1 l2) /\
  rat_poly_mul_guard_Z (rlv_C l1) (rlv_B l2) /\
  rat_poly_mul_guard_Z (rlv_C l2) (rlv_B l1) /\
  rat_poly_sub_guard_Z
    (rat_parallel_line_distance2_c1b2_val_Z l1 l2)
    (rat_parallel_line_distance2_c2b1_val_Z l1 l2) /\
  rat_poly_square_guard_Z
    (rat_parallel_line_distance2_u_val_Z l1 l2) /\
  rat_poly_square_guard_Z
    (rat_parallel_line_distance2_v_val_Z l1 l2) /\
  rat_poly_add_guard_Z
    (rat_parallel_line_distance2_u2_val_Z l1 l2)
    (rat_parallel_line_distance2_v2_val_Z l1 l2) /\
  rat_poly_square_guard_Z (rlv_A l1) /\
  rat_poly_square_guard_Z (rlv_B l1) /\
  rat_poly_add_guard_Z
    (rat_parallel_line_distance2_A1_2_val_Z l1 l2)
    (rat_parallel_line_distance2_B1_2_val_Z l1 l2) /\
  rat_poly_square_guard_Z (rlv_A l2) /\
  rat_poly_square_guard_Z (rlv_B l2) /\
  rat_poly_add_guard_Z
    (rat_parallel_line_distance2_A2_2_val_Z l1 l2)
    (rat_parallel_line_distance2_B2_2_val_Z l1 l2) /\
  rat_poly_mul_guard_Z
    (rat_parallel_line_distance2_norm1_val_Z l1 l2)
    (rat_parallel_line_distance2_norm2_val_Z l1 l2) /\
  rat_poly_div_guard_Z
    (rat_parallel_line_distance2_numerator_val_Z l1 l2)
    (rat_parallel_line_distance2_denominator_val_Z l1 l2) /\
  poly_nonzero_Z
    (rpv_num (rat_parallel_line_distance2_denominator_val_Z l1 l2)).

Definition rat_parallel_line_distance2_output_Z
  (out : addr) (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_undef_Z out.

Definition rat_parallel_line_distance2_workspace_Z
  (ws : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "u")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "v")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "u2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "v2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "numerator")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "norm1")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "norm2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "denominator")).

Definition rat_parallel_line_distance2_workspace_store_Z
  (ws : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2"))
    (rat_parallel_line_distance2_c1a2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1"))
    (rat_parallel_line_distance2_c2a1_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "u"))
    (rat_parallel_line_distance2_u_val_Z l1 l2) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws"))
    (rat_parallel_line_distance2_c1a2_val_Z l1 l2)
    (rat_parallel_line_distance2_c2a1_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2"))
    (rat_parallel_line_distance2_c1b2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1"))
    (rat_parallel_line_distance2_c2b1_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "v"))
    (rat_parallel_line_distance2_v_val_Z l1 l2) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws"))
    (rat_parallel_line_distance2_c1b2_val_Z l1 l2)
    (rat_parallel_line_distance2_c2b1_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "u2"))
    (rat_parallel_line_distance2_u2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "v2"))
    (rat_parallel_line_distance2_v2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "numerator"))
    (rat_parallel_line_distance2_numerator_val_Z l1 l2) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws"))
    (rat_parallel_line_distance2_u2_val_Z l1 l2)
    (rat_parallel_line_distance2_v2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2"))
    (rat_parallel_line_distance2_A1_2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2"))
    (rat_parallel_line_distance2_B1_2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "norm1"))
    (rat_parallel_line_distance2_norm1_val_Z l1 l2) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws"))
    (rat_parallel_line_distance2_A1_2_val_Z l1 l2)
    (rat_parallel_line_distance2_B1_2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2"))
    (rat_parallel_line_distance2_A2_2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2"))
    (rat_parallel_line_distance2_B2_2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "norm2"))
    (rat_parallel_line_distance2_norm2_val_Z l1 l2) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws"))
    (rat_parallel_line_distance2_A2_2_val_Z l1 l2)
    (rat_parallel_line_distance2_B2_2_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_parallel_line_distance2_workspace" ->ₛ "denominator"))
    (rat_parallel_line_distance2_denominator_val_Z l1 l2).

Definition rat_parallel_line_distance2_repr_spec_R
  (l1 l2 : rat_line_val) (r : rat_poly_val) : Prop :=
  rat_lines_parallel_geom l1 l2 /\
  rat_poly_mul_spec_R (rlv_C l1) (rlv_A l2)
    (rat_parallel_line_distance2_c1a2_val_Z l1 l2) /\
  rat_poly_mul_spec_R (rlv_C l2) (rlv_A l1)
    (rat_parallel_line_distance2_c2a1_val_Z l1 l2) /\
  rat_poly_sub_spec_R
    (rat_parallel_line_distance2_c1a2_val_Z l1 l2)
    (rat_parallel_line_distance2_c2a1_val_Z l1 l2)
    (rat_parallel_line_distance2_u_val_Z l1 l2) /\
  rat_poly_mul_spec_R (rlv_C l1) (rlv_B l2)
    (rat_parallel_line_distance2_c1b2_val_Z l1 l2) /\
  rat_poly_mul_spec_R (rlv_C l2) (rlv_B l1)
    (rat_parallel_line_distance2_c2b1_val_Z l1 l2) /\
  rat_poly_sub_spec_R
    (rat_parallel_line_distance2_c1b2_val_Z l1 l2)
    (rat_parallel_line_distance2_c2b1_val_Z l1 l2)
    (rat_parallel_line_distance2_v_val_Z l1 l2) /\
  rat_poly_square_spec_R
    (rat_parallel_line_distance2_u_val_Z l1 l2)
    (rat_parallel_line_distance2_u2_val_Z l1 l2) /\
  rat_poly_square_spec_R
    (rat_parallel_line_distance2_v_val_Z l1 l2)
    (rat_parallel_line_distance2_v2_val_Z l1 l2) /\
  rat_poly_add_spec_R
    (rat_parallel_line_distance2_u2_val_Z l1 l2)
    (rat_parallel_line_distance2_v2_val_Z l1 l2)
    (rat_parallel_line_distance2_numerator_val_Z l1 l2) /\
  rat_poly_square_spec_R (rlv_A l1)
    (rat_parallel_line_distance2_A1_2_val_Z l1 l2) /\
  rat_poly_square_spec_R (rlv_B l1)
    (rat_parallel_line_distance2_B1_2_val_Z l1 l2) /\
  rat_poly_add_spec_R
    (rat_parallel_line_distance2_A1_2_val_Z l1 l2)
    (rat_parallel_line_distance2_B1_2_val_Z l1 l2)
    (rat_parallel_line_distance2_norm1_val_Z l1 l2) /\
  rat_poly_square_spec_R (rlv_A l2)
    (rat_parallel_line_distance2_A2_2_val_Z l1 l2) /\
  rat_poly_square_spec_R (rlv_B l2)
    (rat_parallel_line_distance2_B2_2_val_Z l1 l2) /\
  rat_poly_add_spec_R
    (rat_parallel_line_distance2_A2_2_val_Z l1 l2)
    (rat_parallel_line_distance2_B2_2_val_Z l1 l2)
    (rat_parallel_line_distance2_norm2_val_Z l1 l2) /\
  rat_poly_mul_spec_R
    (rat_parallel_line_distance2_norm1_val_Z l1 l2)
    (rat_parallel_line_distance2_norm2_val_Z l1 l2)
    (rat_parallel_line_distance2_denominator_val_Z l1 l2) /\
  rat_poly_div_spec_R
    (rat_parallel_line_distance2_numerator_val_Z l1 l2)
    (rat_parallel_line_distance2_denominator_val_Z l1 l2)
    r.

Lemma rat_point_from_coords_val_Z_spec : forall x y,
  rat_point_from_coords_spec_Z x y
    (rat_point_from_coords_val_Z x y).
Proof.
  intros.
  unfold rat_point_from_coords_spec_Z.
  reflexivity.
Qed.

Lemma rat_line_from_coeffs_val_Z_spec : forall A B C,
  rat_line_from_coeffs_spec_Z A B C
    (rat_line_from_coeffs_val_Z A B C).
Proof.
  intros.
  unfold rat_line_from_coeffs_spec_Z.
  reflexivity.
Qed.

Lemma rat_line_from_points_val_Z_spec : forall p1 p2,
  rat_line_from_points_guard_Z p1 p2 ->
  rat_line_from_points_spec_Z p1 p2
    (rat_line_from_points_val_Z p1 p2).
Proof.
  intros p1 p2 _.
  unfold rat_line_from_points_spec_Z.
  reflexivity.
Qed.

Lemma rat_line_point_slope_raw_val_Z_spec : forall p slope minus_one,
  rat_line_point_slope_raw_guard_Z p slope minus_one ->
  rat_line_point_slope_raw_spec_Z p slope minus_one
    (rat_line_point_slope_raw_val_Z p slope minus_one).
Proof.
  intros p slope minus_one Hguard.
  unfold rat_line_point_slope_raw_guard_Z in Hguard.
  destruct Hguard as (Hminus & _ & _).
  unfold rat_line_point_slope_raw_spec_Z,
         rat_line_point_slope_raw_val_Z.
  split; [exact Hminus |].
  reflexivity.
Qed.

Lemma rat_line_point_slope_val_Z_spec : forall p slope,
  rat_line_point_slope_guard_Z p slope ->
  rat_line_point_slope_spec_Z p slope
    (rat_line_point_slope_val_Z p slope).
Proof.
  intros p slope _.
  unfold rat_line_point_slope_spec_Z.
  reflexivity.
Qed.

Lemma rat_line_minus_one_val_Z_spec :
  rat_line_minus_one_spec_Z rat_line_minus_one_val_Z.
Proof.
  unfold rat_line_minus_one_spec_Z, rat_line_minus_one_val_Z.
  reflexivity.
Qed.

Lemma rat_line_point_slope_spec_from_raw_spec :
  forall p slope minus_one r,
    rat_line_point_slope_raw_spec_Z p slope minus_one r ->
    rat_line_point_slope_spec_Z p slope r.
Proof.
  intros p slope minus_one r Hraw.
  unfold rat_line_point_slope_raw_spec_Z in Hraw.
  destruct Hraw as (Hminus & Hr).
  unfold rat_line_minus_one_spec_Z in Hminus.
  subst minus_one.
  unfold rat_line_point_slope_spec_Z.
  exact Hr.
Qed.

Lemma rat_line_intersection_val_Z_spec : forall l1 l2,
  rat_line_intersection_guard_Z l1 l2 ->
  rat_line_intersection_spec_R l1 l2
    (rat_line_intersection_val_Z l1 l2).
Proof.
  intros l1 l2 Hguard.
  unfold rat_line_intersection_guard_Z in Hguard.
  destruct Hguard as
    (_ & _ & _ & _ & _ & _ & Hxdiv & _ & _ & _ & Hydiv & _).
  unfold rat_line_intersection_spec_R, rat_line_intersection_repr_spec_R,
         rat_line_intersection_val_Z.
  simpl.
  split.
  - apply rat_poly_div_val_Z_spec; exact Hxdiv.
  - apply rat_poly_div_val_Z_spec; exact Hydiv.
Qed.

Lemma rat_point_distance2_val_Z_spec : forall p1 p2,
  rat_point_distance2_guard_Z p1 p2 ->
  rat_point_distance2_spec_R p1 p2
    (rat_point_distance2_val_Z p1 p2).
Proof.
  intros p1 p2 Hguard.
  unfold rat_point_distance2_guard_Z in Hguard.
  destruct Hguard as (Hdx & Hdy & Hdx2 & Hdy2 & Hadd).
  unfold rat_point_distance2_spec_R, rat_point_distance2_repr_spec_R,
         rat_point_distance2_val_Z.
  apply conj; [apply rat_poly_sub_val_Z_spec; exact Hdx |].
  apply conj; [apply rat_poly_sub_val_Z_spec; exact Hdy |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact Hdx2 |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact Hdy2 |].
  apply rat_poly_add_val_Z_spec; exact Hadd.
Qed.

Lemma sepcon_coq_prop_andp_extract_Z :
  forall (P Q : Assertion) (H : Prop),
    P ** (“ H ” && Q) |-- “ H ”.
Proof.
  intros.
  rewrite derivable1_sepcon_coq_prop_andp_l.
  eapply coq_prop_andp_left; intros HH.
  apply derivable1s_coq_prop_r; exact HH.
Qed.

Lemma sepcon_coq_prop_andp_extract_impl_Z :
  forall (P Q : Assertion) (H G : Prop),
    (H -> G) ->
    P ** (“ H ” && Q) |-- “ G ”.
Proof.
  intros P Q H G Himpl.
  rewrite derivable1_sepcon_coq_prop_andp_l.
  eapply coq_prop_andp_left; intros HH.
  apply derivable1s_coq_prop_r.
  apply Himpl; exact HH.
Qed.

Lemma rat_point_line_distance2_val_Z_spec : forall p l,
  rat_point_line_distance2_guard_Z p l ->
  rat_point_line_distance2_spec_R p l
    (rat_point_line_distance2_val_Z p l).
Proof.
  intros p l Hguard.
  unfold rat_point_line_distance2_guard_Z in Hguard.
  destruct Hguard as
    (Hax & Hby & Heval_sum & Heval & Heval2 & HA2 & HB2 & Hnorm & Hdiv & _).
  unfold rat_point_line_distance2_spec_R, rat_point_line_distance2_repr_spec_R,
         rat_point_line_distance2_val_Z.
  apply conj; [apply rat_poly_mul_val_Z_spec; exact Hax |].
  apply conj; [apply rat_poly_mul_val_Z_spec; exact Hby |].
  apply conj; [apply rat_poly_add_val_Z_spec; exact Heval_sum |].
  apply conj; [apply rat_poly_add_val_Z_spec; exact Heval |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact Heval2 |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact HA2 |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact HB2 |].
  apply conj; [apply rat_poly_add_val_Z_spec; exact Hnorm |].
  apply rat_poly_div_val_Z_spec; exact Hdiv.
Qed.

Lemma rat_parallel_line_distance2_val_Z_spec : forall l1 l2,
  rat_parallel_line_distance2_guard_Z l1 l2 ->
  rat_parallel_line_distance2_repr_spec_R l1 l2
    (rat_parallel_line_distance2_val_Z l1 l2).
Proof.
  intros l1 l2 Hguard.
  unfold rat_parallel_line_distance2_guard_Z in Hguard.
  destruct Hguard as
    (Hpar & Hc1a2 & Hc2a1 & Hu & Hc1b2 & Hc2b1 & Hv &
     Hu2 & Hv2 & Hnum & HA1 & HB1 & Hnorm1 & HA2 & HB2 &
     Hnorm2 & Hden & Hdiv & _).
  unfold rat_parallel_line_distance2_repr_spec_R,
         rat_parallel_line_distance2_val_Z.
  apply conj; [exact Hpar |].
  apply conj; [apply rat_poly_mul_val_Z_spec; exact Hc1a2 |].
  apply conj; [apply rat_poly_mul_val_Z_spec; exact Hc2a1 |].
  apply conj; [apply rat_poly_sub_val_Z_spec; exact Hu |].
  apply conj; [apply rat_poly_mul_val_Z_spec; exact Hc1b2 |].
  apply conj; [apply rat_poly_mul_val_Z_spec; exact Hc2b1 |].
  apply conj; [apply rat_poly_sub_val_Z_spec; exact Hv |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact Hu2 |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact Hv2 |].
  apply conj; [apply rat_poly_add_val_Z_spec; exact Hnum |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact HA1 |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact HB1 |].
  apply conj; [apply rat_poly_add_val_Z_spec; exact Hnorm1 |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact HA2 |].
  apply conj; [apply rat_poly_square_val_Z_spec; exact HB2 |].
  apply conj; [apply rat_poly_add_val_Z_spec; exact Hnorm2 |].
  apply conj; [apply rat_poly_mul_val_Z_spec; exact Hden |].
  apply rat_poly_div_val_Z_spec; exact Hdiv.
Qed.

Record rat_lines_parallel_workspace_val := mk_rat_lines_parallel_workspace_val {
  rlp_left : rat_poly_val;
  rlp_right : rat_poly_val;
  rlp_eq_ws : rat_poly_workspace_val
}.

Record rat_lines_perpendicular_workspace_val := mk_rat_lines_perpendicular_workspace_val {
  rlperp_left : rat_poly_val;
  rlperp_right : rat_poly_val;
  rlperp_sum : rat_poly_val;
  rlperp_sum_ws : rat_poly_workspace_val
}.

Record rat_line_through_point_parallel_workspace_val := mk_rat_line_through_point_parallel_workspace_val {
  rltpp_ax : rat_poly_val;
  rltpp_by : rat_poly_val;
  rltpp_sum : rat_poly_val;
  rltpp_C : rat_poly_val;
  rltpp_sum_ws : rat_poly_workspace_val
}.

Record rat_line_through_point_perpendicular_workspace_val := mk_rat_line_through_point_perpendicular_workspace_val {
  rltperp_negA : rat_poly_val;
  rltperp_Ay : rat_poly_val;
  rltperp_Bx : rat_poly_val;
  rltperp_C : rat_poly_val;
  rltperp_C_ws : rat_poly_workspace_val
}.

Definition rat_line_eval_ax_val_Z (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l) (rpt_x p).

Definition rat_line_eval_by_val_Z (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_B l) (rpt_y p).

Definition rat_line_eval_sum_val_Z (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z (rat_line_eval_ax_val_Z p l) (rat_line_eval_by_val_Z p l).

Definition rat_line_eval_val_Z (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z (rat_line_eval_sum_val_Z p l) (rlv_C l).

Definition rat_line_point_on (p : rat_point_val) (l : rat_line_val) : Prop :=
  rat_poly_zero_spec_R (rat_line_eval_val_Z p l).

Definition rat_line_point_on_Z (p : rat_point_val) (l : rat_line_val) : Prop :=
  rat_line_point_on p l.

Definition rat_line_point_on_spec_R (p : rat_point_val) (l : rat_line_val) : Prop :=
  rat_line_point_on p l.

Lemma rat_line_point_on_Z_sem : forall p l,
  rat_line_point_on_Z p l ->
  rat_line_point_on_spec_R p l.
Proof.
  intros p l Hpoint.
  exact Hpoint.
Qed.

Definition rat_parallel_line_distance2_spec_R
  (l1 l2 : rat_line_val) (r : rat_poly_val) : Prop :=
  rat_parallel_line_distance2_repr_spec_R l1 l2 r.

Definition rat_lines_parallel_left_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l1) (rlv_B l2).

Definition rat_lines_parallel_right_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l2) (rlv_B l1).

Definition rat_lines_parallel_guard_Z (l1 l2 : rat_line_val) : Prop :=
  rat_poly_mul_guard_Z (rlv_A l1) (rlv_B l2) /\
  rat_poly_mul_guard_Z (rlv_A l2) (rlv_B l1) /\
  rat_poly_eq_guard_Z
    (rat_lines_parallel_left_val_Z l1 l2)
    (rat_lines_parallel_right_val_Z l1 l2).

Definition rat_lines_parallel_workspace_Z
  (ws : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_lines_parallel_workspace" ->ₛ "left")) **
  rat_poly_store_undef_Z (&(ws # "rat_lines_parallel_workspace" ->ₛ "right")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_lines_parallel_workspace" ->ₛ "eq_ws")).

Definition rat_lines_parallel_before_eq_frame_Z
  (ws l1_addr l2_addr : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  “ rat_lines_parallel_guard_Z l1 l2 ” &&
  rat_line_store_Z l1_addr l1 **
  rat_line_store_Z l2_addr l2 **
  rat_poly_store_Z (&(ws # "rat_lines_parallel_workspace" ->ₛ "left"))
    (rat_lines_parallel_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_lines_parallel_workspace" ->ₛ "right"))
    (rat_lines_parallel_right_val_Z l1 l2) **
  rat_poly_workspace_undef_Z (&(ws # "rat_lines_parallel_workspace" ->ₛ "eq_ws")).

Definition rat_lines_parallel_workspace_store_Z
  (ws : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_lines_parallel_workspace" ->ₛ "left"))
    (rat_lines_parallel_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_lines_parallel_workspace" ->ₛ "right"))
    (rat_lines_parallel_right_val_Z l1 l2) **
  rat_poly_eq_workspace_result_Z
    (&(ws # "rat_lines_parallel_workspace" ->ₛ "eq_ws"))
    (rat_lines_parallel_left_val_Z l1 l2)
    (rat_lines_parallel_right_val_Z l1 l2).

Definition rat_lines_parallel_result_Z
  (l1 l2 : rat_line_val) (r : Z) : Prop :=
  rat_poly_mul_spec_R (rlv_A l1) (rlv_B l2)
    (rat_lines_parallel_left_val_Z l1 l2) /\
  rat_poly_mul_spec_R (rlv_A l2) (rlv_B l1)
    (rat_lines_parallel_right_val_Z l1 l2) /\
  rat_poly_eq_result_spec_R
    (rat_lines_parallel_left_val_Z l1 l2)
    (rat_lines_parallel_right_val_Z l1 l2)
    r.

Definition rat_lines_parallel_spec_R := rat_lines_parallel_result_Z.

Definition rat_lines_perpendicular_left_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l1) (rlv_A l2).

Definition rat_lines_perpendicular_right_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_B l1) (rlv_B l2).

Definition rat_lines_perpendicular_sum_val_Z (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_lines_perpendicular_left_val_Z l1 l2)
    (rat_lines_perpendicular_right_val_Z l1 l2).

Definition rat_lines_perpendicular_geom (l1 l2 : rat_line_val) : Prop :=
  rat_poly_zero_spec_R (rat_lines_perpendicular_sum_val_Z l1 l2).

Definition rat_lines_perpendicular_Z (l1 l2 : rat_line_val) : Prop :=
  rat_lines_perpendicular_geom l1 l2.

Definition rat_lines_perpendicular_guard_Z (l1 l2 : rat_line_val) : Prop :=
  rat_poly_mul_guard_Z (rlv_A l1) (rlv_A l2) /\
  rat_poly_mul_guard_Z (rlv_B l1) (rlv_B l2) /\
  rat_poly_add_guard_Z
    (rat_lines_perpendicular_left_val_Z l1 l2)
    (rat_lines_perpendicular_right_val_Z l1 l2).

Definition rat_lines_perpendicular_workspace_Z
  (ws : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "left")) **
  rat_poly_store_undef_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "right")) **
  rat_poly_store_undef_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "sum")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws")).

Definition rat_lines_perpendicular_before_sum_frame_Z
  (ws l1_addr l2_addr : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  “ rat_lines_perpendicular_guard_Z l1 l2 ” &&
  rat_line_store_Z l1_addr l1 **
  rat_line_store_Z l2_addr l2 **
  rat_poly_store_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "left"))
    (rat_lines_perpendicular_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "right"))
    (rat_lines_perpendicular_right_val_Z l1 l2) **
  rat_poly_store_undef_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "sum")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws")).

Definition rat_lines_perpendicular_workspace_store_Z
  (ws : addr)
  (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "left"))
    (rat_lines_perpendicular_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "right"))
    (rat_lines_perpendicular_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "sum"))
    (rat_lines_perpendicular_sum_val_Z l1 l2) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws"))
    (rat_lines_perpendicular_left_val_Z l1 l2)
    (rat_lines_perpendicular_right_val_Z l1 l2).

Definition rat_lines_perpendicular_result_Z
  (l1 l2 : rat_line_val) (r : Z) : Prop :=
  rat_poly_mul_spec_R (rlv_A l1) (rlv_A l2)
    (rat_lines_perpendicular_left_val_Z l1 l2) /\
  rat_poly_mul_spec_R (rlv_B l1) (rlv_B l2)
    (rat_lines_perpendicular_right_val_Z l1 l2) /\
  rat_poly_add_spec_R
    (rat_lines_perpendicular_left_val_Z l1 l2)
    (rat_lines_perpendicular_right_val_Z l1 l2)
    (rat_lines_perpendicular_sum_val_Z l1 l2) /\
  rat_poly_is_zero_spec_R
    (rat_lines_perpendicular_sum_val_Z l1 l2)
    r.

Definition rat_lines_perpendicular_spec_R := rat_lines_perpendicular_result_Z.

Definition rat_line_through_point_parallel_ax_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l) (rpt_x p).

Definition rat_line_through_point_parallel_by_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_B l) (rpt_y p).

Definition rat_line_through_point_parallel_sum_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_line_through_point_parallel_ax_val_Z p l)
    (rat_line_through_point_parallel_by_val_Z p l).

Definition rat_line_through_point_parallel_C_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_neg_val_Z (rat_line_through_point_parallel_sum_val_Z p l).

Definition rat_line_through_point_parallel_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_line_val :=
  rat_line_from_coeffs_val_Z
    (rlv_A l)
    (rlv_B l)
    (rat_line_through_point_parallel_C_val_Z p l).

Definition rat_line_through_point_parallel_guard_Z
  (p : rat_point_val) (l : rat_line_val) : Prop :=
  rat_poly_mul_guard_Z (rlv_A l) (rpt_x p) /\
  rat_poly_mul_guard_Z (rlv_B l) (rpt_y p) /\
  rat_poly_add_guard_Z
    (rat_line_through_point_parallel_ax_val_Z p l)
    (rat_line_through_point_parallel_by_val_Z p l) /\
  rat_poly_neg_guard_Z
    (rat_line_through_point_parallel_sum_val_Z p l).

Definition rat_line_through_point_parallel_output_Z
  (out : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  rat_line_store_undef_Z out.

Definition rat_line_through_point_parallel_workspace_Z
  (ws : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "ax")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "by")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "C")).

Definition rat_line_through_point_parallel_before_sum_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_line_through_point_parallel_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "ax"))
    (rat_line_through_point_parallel_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "by"))
    (rat_line_through_point_parallel_by_val_Z p l) **
  rat_line_store_undef_Z out **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "C")).

Definition rat_line_through_point_parallel_before_C_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_line_through_point_parallel_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "ax"))
    (rat_line_through_point_parallel_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "by"))
    (rat_line_through_point_parallel_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum"))
    (rat_line_through_point_parallel_sum_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws"))
    (rat_line_through_point_parallel_ax_val_Z p l)
    (rat_line_through_point_parallel_by_val_Z p l) **
  rat_line_store_undef_Z out **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "C")).

Definition rat_line_through_point_parallel_before_line_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_line_through_point_parallel_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "ax"))
    (rat_line_through_point_parallel_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "by"))
    (rat_line_through_point_parallel_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum"))
    (rat_line_through_point_parallel_sum_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws"))
    (rat_line_through_point_parallel_ax_val_Z p l)
    (rat_line_through_point_parallel_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "C"))
    (rat_line_through_point_parallel_C_val_Z p l) **
  rat_line_store_undef_Z out.

Definition rat_line_through_point_parallel_workspace_store_Z
  (ws : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "ax"))
    (rat_line_through_point_parallel_ax_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "by"))
    (rat_line_through_point_parallel_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum"))
    (rat_line_through_point_parallel_sum_val_Z p l) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws"))
    (rat_line_through_point_parallel_ax_val_Z p l)
    (rat_line_through_point_parallel_by_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_parallel_workspace" ->ₛ "C"))
    (rat_line_through_point_parallel_C_val_Z p l).

Definition rat_line_through_point_parallel_spec_R
  (p : rat_point_val) (l r : rat_line_val) : Prop :=
  rat_poly_mul_spec_R (rlv_A l) (rpt_x p)
    (rat_line_through_point_parallel_ax_val_Z p l) /\
  rat_poly_mul_spec_R (rlv_B l) (rpt_y p)
    (rat_line_through_point_parallel_by_val_Z p l) /\
  rat_poly_add_spec_R
    (rat_line_through_point_parallel_ax_val_Z p l)
    (rat_line_through_point_parallel_by_val_Z p l)
    (rat_line_through_point_parallel_sum_val_Z p l) /\
  rat_poly_neg_spec_R
    (rat_line_through_point_parallel_sum_val_Z p l)
    (rat_line_through_point_parallel_C_val_Z p l) /\
  rat_line_from_coeffs_spec_Z
    (rlv_A l)
    (rlv_B l)
    (rat_line_through_point_parallel_C_val_Z p l)
    r.

Definition rat_line_through_point_perpendicular_negA_val_Z
  (l : rat_line_val) : rat_poly_val :=
  rat_poly_neg_val_Z (rlv_A l).

Definition rat_line_through_point_perpendicular_Ay_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l) (rpt_y p).

Definition rat_line_through_point_perpendicular_Bx_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_B l) (rpt_x p).

Definition rat_line_through_point_perpendicular_C_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_line_through_point_perpendicular_Ay_val_Z p l)
    (rat_line_through_point_perpendicular_Bx_val_Z p l).

Definition rat_line_through_point_perpendicular_val_Z
  (p : rat_point_val) (l : rat_line_val) : rat_line_val :=
  rat_line_from_coeffs_val_Z
    (rlv_B l)
    (rat_line_through_point_perpendicular_negA_val_Z l)
    (rat_line_through_point_perpendicular_C_val_Z p l).

Definition rat_line_through_point_perpendicular_guard_Z
  (p : rat_point_val) (l : rat_line_val) : Prop :=
  rat_poly_neg_guard_Z (rlv_A l) /\
  rat_poly_mul_guard_Z (rlv_A l) (rpt_y p) /\
  rat_poly_mul_guard_Z (rlv_B l) (rpt_x p) /\
  rat_poly_sub_guard_Z
    (rat_line_through_point_perpendicular_Ay_val_Z p l)
    (rat_line_through_point_perpendicular_Bx_val_Z p l).

Definition rat_line_through_point_perpendicular_output_Z
  (out : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  rat_line_store_undef_Z out.

Definition rat_line_through_point_perpendicular_workspace_Z
  (ws : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "C")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws")).

Definition rat_line_through_point_perpendicular_before_C_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_line_through_point_perpendicular_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA"))
    (rat_line_through_point_perpendicular_negA_val_Z l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay"))
    (rat_line_through_point_perpendicular_Ay_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx"))
    (rat_line_through_point_perpendicular_Bx_val_Z p l) **
  rat_line_store_undef_Z out **
  rat_poly_store_undef_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "C")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws")).

Definition rat_line_through_point_perpendicular_before_line_frame_Z
  (ws out p_addr l_addr : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  “ rat_line_through_point_perpendicular_guard_Z p l ” &&
  rat_point_store_Z p_addr p **
  rat_line_store_Z l_addr l **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA"))
    (rat_line_through_point_perpendicular_negA_val_Z l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay"))
    (rat_line_through_point_perpendicular_Ay_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx"))
    (rat_line_through_point_perpendicular_Bx_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "C"))
    (rat_line_through_point_perpendicular_C_val_Z p l) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws"))
    (rat_line_through_point_perpendicular_Ay_val_Z p l)
    (rat_line_through_point_perpendicular_Bx_val_Z p l) **
  rat_line_store_undef_Z out.

Definition rat_line_through_point_perpendicular_workspace_store_Z
  (ws : addr)
  (p : rat_point_val) (l : rat_line_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA"))
    (rat_line_through_point_perpendicular_negA_val_Z l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay"))
    (rat_line_through_point_perpendicular_Ay_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx"))
    (rat_line_through_point_perpendicular_Bx_val_Z p l) **
  rat_poly_store_Z (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "C"))
    (rat_line_through_point_perpendicular_C_val_Z p l) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws"))
    (rat_line_through_point_perpendicular_Ay_val_Z p l)
    (rat_line_through_point_perpendicular_Bx_val_Z p l).

Definition rat_line_through_point_perpendicular_spec_R
  (p : rat_point_val) (l r : rat_line_val) : Prop :=
  rat_poly_neg_spec_R (rlv_A l)
    (rat_line_through_point_perpendicular_negA_val_Z l) /\
  rat_poly_mul_spec_R (rlv_A l) (rpt_y p)
    (rat_line_through_point_perpendicular_Ay_val_Z p l) /\
  rat_poly_mul_spec_R (rlv_B l) (rpt_x p)
    (rat_line_through_point_perpendicular_Bx_val_Z p l) /\
  rat_poly_sub_spec_R
    (rat_line_through_point_perpendicular_Ay_val_Z p l)
    (rat_line_through_point_perpendicular_Bx_val_Z p l)
    (rat_line_through_point_perpendicular_C_val_Z p l) /\
  rat_line_from_coeffs_spec_Z
    (rlv_B l)
    (rat_line_through_point_perpendicular_negA_val_Z l)
    (rat_line_through_point_perpendicular_C_val_Z p l)
    r.

Lemma rat_lines_parallel_val_Z_spec : forall l1 l2 r,
  rat_poly_eq_result_spec_R
    (rat_lines_parallel_left_val_Z l1 l2)
    (rat_lines_parallel_right_val_Z l1 l2) r ->
  rat_poly_mul_spec_R (rlv_A l1) (rlv_B l2)
    (rat_lines_parallel_left_val_Z l1 l2) ->
  rat_poly_mul_spec_R (rlv_A l2) (rlv_B l1)
    (rat_lines_parallel_right_val_Z l1 l2) ->
  rat_lines_parallel_result_Z l1 l2 r.
Proof.
  intros l1 l2 r Heq Hleft Hright.
  unfold rat_lines_parallel_result_Z.
  split; [exact Hleft |].
  split; [exact Hright |].
  exact Heq.
Qed.

Lemma rat_lines_perpendicular_val_Z_spec : forall l1 l2 r,
  rat_poly_is_zero_spec_R (rat_lines_perpendicular_sum_val_Z l1 l2) r ->
  rat_poly_mul_spec_R (rlv_A l1) (rlv_A l2)
    (rat_lines_perpendicular_left_val_Z l1 l2) ->
  rat_poly_mul_spec_R (rlv_B l1) (rlv_B l2)
    (rat_lines_perpendicular_right_val_Z l1 l2) ->
  rat_poly_add_spec_R
    (rat_lines_perpendicular_left_val_Z l1 l2)
    (rat_lines_perpendicular_right_val_Z l1 l2)
    (rat_lines_perpendicular_sum_val_Z l1 l2) ->
  rat_lines_perpendicular_result_Z l1 l2 r.
Proof.
  intros l1 l2 r Hzero Hleft Hright Hsum.
  unfold rat_lines_perpendicular_result_Z.
  split; [exact Hleft |].
  split; [exact Hright |].
  split; [exact Hsum |].
  exact Hzero.
Qed.

Lemma rat_line_through_point_parallel_val_Z_spec : forall p l,
  rat_line_through_point_parallel_guard_Z p l ->
  rat_line_through_point_parallel_spec_R p l
    (rat_line_through_point_parallel_val_Z p l).
Proof.
  intros p l Hguard.
  unfold rat_line_through_point_parallel_guard_Z in Hguard.
  destruct Hguard as (Hax & Hby & Hsum & HC).
  unfold rat_line_through_point_parallel_spec_R,
         rat_line_through_point_parallel_val_Z.
  split; [apply rat_poly_mul_val_Z_spec; exact Hax |].
  split; [apply rat_poly_mul_val_Z_spec; exact Hby |].
  split; [apply rat_poly_add_val_Z_spec; exact Hsum |].
  split; [apply rat_poly_neg_val_Z_spec; exact HC |].
  apply rat_line_from_coeffs_val_Z_spec.
Qed.

Lemma rat_line_through_point_perpendicular_val_Z_spec : forall p l,
  rat_line_through_point_perpendicular_guard_Z p l ->
  rat_line_through_point_perpendicular_spec_R p l
    (rat_line_through_point_perpendicular_val_Z p l).
Proof.
  intros p l Hguard.
  unfold rat_line_through_point_perpendicular_guard_Z in Hguard.
  destruct Hguard as (Hneg & HAy & HBx & HC).
  unfold rat_line_through_point_perpendicular_spec_R,
         rat_line_through_point_perpendicular_val_Z.
  split; [apply rat_poly_neg_val_Z_spec; exact Hneg |].
  split; [apply rat_poly_mul_val_Z_spec; exact HAy |].
  split; [apply rat_poly_mul_val_Z_spec; exact HBx |].
  split; [apply rat_poly_sub_val_Z_spec; exact HC |].
  apply rat_line_from_coeffs_val_Z_spec.
Qed.
