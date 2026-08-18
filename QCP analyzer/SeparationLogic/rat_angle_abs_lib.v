Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_line_abs_lib.

Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.

Record rat_angle_val := mk_rat_angle_val {
  rav_det : rat_poly_val;
  rav_dot : rat_poly_val
}.

Definition rat_angle_store_Z (p : addr) (a : rat_angle_val) : Assertion :=
  rat_poly_store_Z (&(p # "rat_angle" ->ₛ "det")) (rav_det a) **
  rat_poly_store_Z (&(p # "rat_angle" ->ₛ "dot")) (rav_dot a).

Definition rat_angle_store_undef_Z (p : addr) : Assertion :=
  rat_poly_store_undef_Z (&(p # "rat_angle" ->ₛ "det")) **
  rat_poly_store_undef_Z (&(p # "rat_angle" ->ₛ "dot")).

Lemma rat_angle_store_Z_from_det_dot : forall p a,
  rat_poly_store_Z (&(p # "rat_angle" ->ₛ "det")) (rav_det a) **
  rat_poly_store_Z (&(p # "rat_angle" ->ₛ "dot")) (rav_dot a)
  |-- rat_angle_store_Z p a.
Proof.
  intros.
  unfold rat_angle_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_angle_store_Z_to_det_dot : forall p a,
  rat_angle_store_Z p a
  |-- rat_poly_store_Z (&(p # "rat_angle" ->ₛ "det")) (rav_det a) **
      rat_poly_store_Z (&(p # "rat_angle" ->ₛ "dot")) (rav_dot a).
Proof.
  intros.
  unfold rat_angle_store_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_angle_store_undef_Z_from_det_dot : forall p,
  rat_poly_store_undef_Z (&(p # "rat_angle" ->ₛ "det")) **
  rat_poly_store_undef_Z (&(p # "rat_angle" ->ₛ "dot"))
  |-- rat_angle_store_undef_Z p.
Proof.
  intros.
  unfold rat_angle_store_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_angle_store_undef_Z_to_det_dot : forall p,
  rat_angle_store_undef_Z p
  |-- rat_poly_store_undef_Z (&(p # "rat_angle" ->ₛ "det")) **
      rat_poly_store_undef_Z (&(p # "rat_angle" ->ₛ "dot")).
Proof.
  intros.
  unfold rat_angle_store_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Definition rat_angle_det_dot_equiv_spec_R
  (det dot : rat_poly_val) (r : rat_angle_val) : Prop :=
  rat_poly_eq_spec_R
    (rat_poly_mul_val_Z det (rav_dot r))
    (rat_poly_mul_val_Z (rav_det r) dot).

Definition rat_angle_from_det_dot_guard_Z
  (_ _ : rat_poly_val) : Prop := True.

Definition rat_angle_from_det_dot_val_Z
  (det dot : rat_poly_val) : rat_angle_val :=
  mk_rat_angle_val
    (rat_poly_copy_val_Z det)
    (rat_poly_copy_val_Z dot).

Definition rat_angle_from_det_dot_spec_Z
  (det dot : rat_poly_val) (r : rat_angle_val) : Prop :=
  r = rat_angle_from_det_dot_val_Z det dot.

Definition rat_angle_from_lines_det_left_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l1) (rlv_B l2).

Definition rat_angle_from_lines_det_right_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l2) (rlv_B l1).

Definition rat_angle_from_lines_dot_left_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_A l1) (rlv_A l2).

Definition rat_angle_from_lines_dot_right_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rlv_B l1) (rlv_B l2).

Definition rat_angle_from_lines_det_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_angle_from_lines_det_left_val_Z l1 l2)
    (rat_angle_from_lines_det_right_val_Z l1 l2).

Definition rat_angle_from_lines_dot_val_Z
  (l1 l2 : rat_line_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_angle_from_lines_dot_left_val_Z l1 l2)
    (rat_angle_from_lines_dot_right_val_Z l1 l2).

Definition rat_angle_from_lines_val_Z
  (l1 l2 : rat_line_val) : rat_angle_val :=
  mk_rat_angle_val
    (rat_angle_from_lines_det_val_Z l1 l2)
    (rat_angle_from_lines_dot_val_Z l1 l2).

Definition rat_angle_from_lines_guard_Z
  (l1 l2 : rat_line_val) : Prop :=
  rat_poly_mul_guard_Z (rlv_A l1) (rlv_B l2) /\
  rat_poly_mul_guard_Z (rlv_A l2) (rlv_B l1) /\
  rat_poly_sub_guard_Z
    (rat_angle_from_lines_det_left_val_Z l1 l2)
    (rat_angle_from_lines_det_right_val_Z l1 l2) /\
  rat_poly_mul_guard_Z (rlv_A l1) (rlv_A l2) /\
  rat_poly_mul_guard_Z (rlv_B l1) (rlv_B l2) /\
  rat_poly_add_guard_Z
    (rat_angle_from_lines_dot_left_val_Z l1 l2)
    (rat_angle_from_lines_dot_right_val_Z l1 l2).

Definition rat_angle_from_lines_workspace_undef_Z
  (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_line_angle_workspace" ->ₛ "det_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_angle_workspace" ->ₛ "det_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_angle_workspace" ->ₛ "dot_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_angle_workspace" ->ₛ "dot_right")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_angle_workspace" ->ₛ "det_ws")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_angle_workspace" ->ₛ "dot_ws")).

Definition rat_angle_from_lines_workspace_result_Z
  (ws : addr) (l1 l2 : rat_line_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_line_angle_workspace" ->ₛ "det_left"))
    (rat_angle_from_lines_det_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_angle_workspace" ->ₛ "det_right"))
    (rat_angle_from_lines_det_right_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_angle_workspace" ->ₛ "dot_left"))
    (rat_angle_from_lines_dot_left_val_Z l1 l2) **
  rat_poly_store_Z (&(ws # "rat_line_angle_workspace" ->ₛ "dot_right"))
    (rat_angle_from_lines_dot_right_val_Z l1 l2) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_angle_workspace" ->ₛ "det_ws"))
    (rat_angle_from_lines_det_left_val_Z l1 l2)
    (rat_angle_from_lines_det_right_val_Z l1 l2) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_line_angle_workspace" ->ₛ "dot_ws"))
    (rat_angle_from_lines_dot_left_val_Z l1 l2)
    (rat_angle_from_lines_dot_right_val_Z l1 l2).

Definition rat_angle_from_lines_spec_R
  (l1 l2 : rat_line_val) (r : rat_angle_val) : Prop :=
  rat_angle_det_dot_equiv_spec_R
    (rat_angle_from_lines_det_val_Z l1 l2)
    (rat_angle_from_lines_dot_val_Z l1 l2)
    r.

Definition rat_angle_tan_guard_Z
  (a : rat_angle_val) : Prop :=
  rat_poly_div_guard_Z (rav_det a) (rav_dot a).

Definition rat_angle_tan_val_Z
  (a : rat_angle_val) : rat_poly_val :=
  rat_poly_div_val_Z (rav_det a) (rav_dot a).

Definition rat_angle_tan_spec_R
  (a : rat_angle_val) (r : rat_poly_val) : Prop :=
  rat_poly_div_spec_R (rav_det a) (rav_dot a) r.

Definition rat_angle_eq_left_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a1) (rav_dot a2).

Definition rat_angle_eq_right_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a2) (rav_dot a1).

Definition rat_angle_eq_guard_Z
  (a1 a2 : rat_angle_val) : Prop :=
  rat_poly_mul_guard_Z (rav_det a1) (rav_dot a2) /\
  rat_poly_mul_guard_Z (rav_det a2) (rav_dot a1) /\
  rat_poly_eq_guard_Z
    (rat_angle_eq_left_val_Z a1 a2)
    (rat_angle_eq_right_val_Z a1 a2).

Definition rat_angle_eq_workspace_undef_Z
  (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_angle_eq_workspace" ->ₛ "left")) **
  rat_poly_store_undef_Z (&(ws # "rat_angle_eq_workspace" ->ₛ "right")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_angle_eq_workspace" ->ₛ "eq_ws")).

Definition rat_angle_eq_workspace_result_Z
  (ws : addr) (a1 a2 : rat_angle_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_angle_eq_workspace" ->ₛ "left"))
    (rat_angle_eq_left_val_Z a1 a2) **
  rat_poly_store_Z (&(ws # "rat_angle_eq_workspace" ->ₛ "right"))
    (rat_angle_eq_right_val_Z a1 a2) **
  rat_poly_eq_workspace_result_Z
    (&(ws # "rat_angle_eq_workspace" ->ₛ "eq_ws"))
    (rat_angle_eq_left_val_Z a1 a2)
    (rat_angle_eq_right_val_Z a1 a2).

Definition rat_angle_eq_spec_R
  (a1 a2 : rat_angle_val) (r : Z) : Prop :=
  rat_poly_eq_result_spec_R
    (rat_angle_eq_left_val_Z a1 a2)
    (rat_angle_eq_right_val_Z a1 a2)
    r.

Definition rat_angle_add_det_left_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a1) (rav_dot a2).

Definition rat_angle_add_det_right_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_dot a1) (rav_det a2).

Definition rat_angle_add_dot_left_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_dot a1) (rav_dot a2).

Definition rat_angle_add_dot_right_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a1) (rav_det a2).

Definition rat_angle_add_det_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_angle_add_det_left_val_Z a1 a2)
    (rat_angle_add_det_right_val_Z a1 a2).

Definition rat_angle_add_dot_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_angle_add_dot_left_val_Z a1 a2)
    (rat_angle_add_dot_right_val_Z a1 a2).

Definition rat_angle_add_val_Z
  (a1 a2 : rat_angle_val) : rat_angle_val :=
  mk_rat_angle_val
    (rat_angle_add_det_val_Z a1 a2)
    (rat_angle_add_dot_val_Z a1 a2).

Definition rat_angle_add_guard_Z
  (a1 a2 : rat_angle_val) : Prop :=
  rat_poly_mul_guard_Z (rav_det a1) (rav_dot a2) /\
  rat_poly_mul_guard_Z (rav_dot a1) (rav_det a2) /\
  rat_poly_add_guard_Z
    (rat_angle_add_det_left_val_Z a1 a2)
    (rat_angle_add_det_right_val_Z a1 a2) /\
  rat_poly_mul_guard_Z (rav_dot a1) (rav_dot a2) /\
  rat_poly_mul_guard_Z (rav_det a1) (rav_det a2) /\
  rat_poly_sub_guard_Z
    (rat_angle_add_dot_left_val_Z a1 a2)
    (rat_angle_add_dot_right_val_Z a1 a2).

Definition rat_angle_add_workspace_undef_Z
  (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_right")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_ws")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_ws")).

Definition rat_angle_add_workspace_result_Z
  (ws : addr) (a1 a2 : rat_angle_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_left"))
    (rat_angle_add_det_left_val_Z a1 a2) **
  rat_poly_store_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_right"))
    (rat_angle_add_det_right_val_Z a1 a2) **
  rat_poly_store_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_left"))
    (rat_angle_add_dot_left_val_Z a1 a2) **
  rat_poly_store_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_right"))
    (rat_angle_add_dot_right_val_Z a1 a2) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_angle_binary_workspace" ->ₛ "det_ws"))
    (rat_angle_add_det_left_val_Z a1 a2)
    (rat_angle_add_det_right_val_Z a1 a2) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_ws"))
    (rat_angle_add_dot_left_val_Z a1 a2)
    (rat_angle_add_dot_right_val_Z a1 a2).

Definition rat_angle_add_spec_R
  (a1 a2 : rat_angle_val) (r : rat_angle_val) : Prop :=
  rat_angle_det_dot_equiv_spec_R
    (rat_angle_add_det_val_Z a1 a2)
    (rat_angle_add_dot_val_Z a1 a2)
    r.

Definition rat_angle_sub_det_left_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a1) (rav_dot a2).

Definition rat_angle_sub_det_right_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_dot a1) (rav_det a2).

Definition rat_angle_sub_dot_left_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_dot a1) (rav_dot a2).

Definition rat_angle_sub_dot_right_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a1) (rav_det a2).

Definition rat_angle_sub_det_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_angle_sub_det_left_val_Z a1 a2)
    (rat_angle_sub_det_right_val_Z a1 a2).

Definition rat_angle_sub_dot_val_Z
  (a1 a2 : rat_angle_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_angle_sub_dot_left_val_Z a1 a2)
    (rat_angle_sub_dot_right_val_Z a1 a2).

Definition rat_angle_sub_val_Z
  (a1 a2 : rat_angle_val) : rat_angle_val :=
  mk_rat_angle_val
    (rat_angle_sub_det_val_Z a1 a2)
    (rat_angle_sub_dot_val_Z a1 a2).

Definition rat_angle_sub_guard_Z
  (a1 a2 : rat_angle_val) : Prop :=
  rat_poly_mul_guard_Z (rav_det a1) (rav_dot a2) /\
  rat_poly_mul_guard_Z (rav_dot a1) (rav_det a2) /\
  rat_poly_sub_guard_Z
    (rat_angle_sub_det_left_val_Z a1 a2)
    (rat_angle_sub_det_right_val_Z a1 a2) /\
  rat_poly_mul_guard_Z (rav_dot a1) (rav_dot a2) /\
  rat_poly_mul_guard_Z (rav_det a1) (rav_det a2) /\
  rat_poly_add_guard_Z
    (rat_angle_sub_dot_left_val_Z a1 a2)
    (rat_angle_sub_dot_right_val_Z a1 a2).

Definition rat_angle_sub_workspace_undef_Z
  (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_right")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_ws")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_ws")).

Definition rat_angle_sub_workspace_result_Z
  (ws : addr) (a1 a2 : rat_angle_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_left"))
    (rat_angle_sub_det_left_val_Z a1 a2) **
  rat_poly_store_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "det_right"))
    (rat_angle_sub_det_right_val_Z a1 a2) **
  rat_poly_store_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_left"))
    (rat_angle_sub_dot_left_val_Z a1 a2) **
  rat_poly_store_Z (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_right"))
    (rat_angle_sub_dot_right_val_Z a1 a2) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_angle_binary_workspace" ->ₛ "det_ws"))
    (rat_angle_sub_det_left_val_Z a1 a2)
    (rat_angle_sub_det_right_val_Z a1 a2) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_angle_binary_workspace" ->ₛ "dot_ws"))
    (rat_angle_sub_dot_left_val_Z a1 a2)
    (rat_angle_sub_dot_right_val_Z a1 a2).

Definition rat_angle_sub_spec_R
  (a1 a2 : rat_angle_val) (r : rat_angle_val) : Prop :=
  rat_angle_det_dot_equiv_spec_R
    (rat_angle_sub_det_val_Z a1 a2)
    (rat_angle_sub_dot_val_Z a1 a2)
    r.

Definition rat_line_rotate_positive_A_left_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_dot a) (rlv_A l).

Definition rat_line_rotate_positive_A_right_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a) (rlv_B l).

Definition rat_line_rotate_positive_A_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_line_rotate_positive_A_left_val_Z l a)
    (rat_line_rotate_positive_A_right_val_Z l a).

Definition rat_line_rotate_positive_B_left_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a) (rlv_A l).

Definition rat_line_rotate_positive_B_right_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_dot a) (rlv_B l).

Definition rat_line_rotate_positive_B_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_line_rotate_positive_B_left_val_Z l a)
    (rat_line_rotate_positive_B_right_val_Z l a).

Definition rat_line_rotate_positive_ax_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_line_rotate_positive_A_val_Z l a)
    (rpt_x p).

Definition rat_line_rotate_positive_by_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_line_rotate_positive_B_val_Z l a)
    (rpt_y p).

Definition rat_line_rotate_positive_sum_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_line_rotate_positive_ax_val_Z p l a)
    (rat_line_rotate_positive_by_val_Z p l a).

Definition rat_line_rotate_positive_C_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_neg_val_Z (rat_line_rotate_positive_sum_val_Z p l a).

Definition rat_line_rotate_positive_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_line_val :=
  mk_rat_line_val
    (rat_line_rotate_positive_A_val_Z l a)
    (rat_line_rotate_positive_B_val_Z l a)
    (rat_line_rotate_positive_C_val_Z p l a).

Definition rat_line_rotate_positive_guard_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : Prop :=
  rat_line_point_on p l /\
  rat_poly_mul_guard_Z (rav_dot a) (rlv_A l) /\
  rat_poly_mul_guard_Z (rav_det a) (rlv_B l) /\
  rat_poly_sub_guard_Z
    (rat_line_rotate_positive_A_left_val_Z l a)
    (rat_line_rotate_positive_A_right_val_Z l a) /\
  rat_poly_mul_guard_Z (rav_det a) (rlv_A l) /\
  rat_poly_mul_guard_Z (rav_dot a) (rlv_B l) /\
  rat_poly_add_guard_Z
    (rat_line_rotate_positive_B_left_val_Z l a)
    (rat_line_rotate_positive_B_right_val_Z l a) /\
  rat_poly_mul_guard_Z (rat_line_rotate_positive_A_val_Z l a) (rpt_x p) /\
  rat_poly_mul_guard_Z (rat_line_rotate_positive_B_val_Z l a) (rpt_y p) /\
  rat_poly_add_guard_Z
    (rat_line_rotate_positive_ax_val_Z p l a)
    (rat_line_rotate_positive_by_val_Z p l a) /\
  rat_poly_neg_guard_Z (rat_line_rotate_positive_sum_val_Z p l a).

Definition rat_line_rotate_positive_workspace_undef_Z
  (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "ax")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "by")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "sum")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_ws")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_ws")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "sum_ws")).

Definition rat_line_rotate_positive_workspace_result_Z
  (ws : addr) (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_left"))
    (rat_line_rotate_positive_A_left_val_Z l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_right"))
    (rat_line_rotate_positive_A_right_val_Z l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_left"))
    (rat_line_rotate_positive_B_left_val_Z l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_right"))
    (rat_line_rotate_positive_B_right_val_Z l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "ax"))
    (rat_line_rotate_positive_ax_val_Z p l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "by"))
    (rat_line_rotate_positive_by_val_Z p l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "sum"))
    (rat_line_rotate_positive_sum_val_Z p l a) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_rotate_workspace" ->ₛ "A_ws"))
    (rat_line_rotate_positive_A_left_val_Z l a)
    (rat_line_rotate_positive_A_right_val_Z l a) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_line_rotate_workspace" ->ₛ "B_ws"))
    (rat_line_rotate_positive_B_left_val_Z l a)
    (rat_line_rotate_positive_B_right_val_Z l a) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_line_rotate_workspace" ->ₛ "sum_ws"))
    (rat_line_rotate_positive_ax_val_Z p l a)
    (rat_line_rotate_positive_by_val_Z p l a).

Definition rat_line_rotate_positive_spec_R
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) (r : rat_line_val) : Prop :=
  rat_line_point_on_spec_R p r /\
  rat_angle_from_lines_spec_R l r a.

Definition rat_line_rotate_negative_A_left_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_dot a) (rlv_A l).

Definition rat_line_rotate_negative_A_right_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a) (rlv_B l).

Definition rat_line_rotate_negative_A_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_line_rotate_negative_A_left_val_Z l a)
    (rat_line_rotate_negative_A_right_val_Z l a).

Definition rat_line_rotate_negative_B_left_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_dot a) (rlv_B l).

Definition rat_line_rotate_negative_B_right_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rav_det a) (rlv_A l).

Definition rat_line_rotate_negative_B_val_Z
  (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_line_rotate_negative_B_left_val_Z l a)
    (rat_line_rotate_negative_B_right_val_Z l a).

Definition rat_line_rotate_negative_ax_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_line_rotate_negative_A_val_Z l a)
    (rpt_x p).

Definition rat_line_rotate_negative_by_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_line_rotate_negative_B_val_Z l a)
    (rpt_y p).

Definition rat_line_rotate_negative_sum_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_line_rotate_negative_ax_val_Z p l a)
    (rat_line_rotate_negative_by_val_Z p l a).

Definition rat_line_rotate_negative_C_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_poly_val :=
  rat_poly_neg_val_Z (rat_line_rotate_negative_sum_val_Z p l a).

Definition rat_line_rotate_negative_val_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : rat_line_val :=
  mk_rat_line_val
    (rat_line_rotate_negative_A_val_Z l a)
    (rat_line_rotate_negative_B_val_Z l a)
    (rat_line_rotate_negative_C_val_Z p l a).

Definition rat_line_rotate_negative_guard_Z
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : Prop :=
  rat_line_point_on p l /\
  rat_poly_mul_guard_Z (rav_dot a) (rlv_A l) /\
  rat_poly_mul_guard_Z (rav_det a) (rlv_B l) /\
  rat_poly_add_guard_Z
    (rat_line_rotate_negative_A_left_val_Z l a)
    (rat_line_rotate_negative_A_right_val_Z l a) /\
  rat_poly_mul_guard_Z (rav_dot a) (rlv_B l) /\
  rat_poly_mul_guard_Z (rav_det a) (rlv_A l) /\
  rat_poly_sub_guard_Z
    (rat_line_rotate_negative_B_left_val_Z l a)
    (rat_line_rotate_negative_B_right_val_Z l a) /\
  rat_poly_mul_guard_Z (rat_line_rotate_negative_A_val_Z l a) (rpt_x p) /\
  rat_poly_mul_guard_Z (rat_line_rotate_negative_B_val_Z l a) (rpt_y p) /\
  rat_poly_add_guard_Z
    (rat_line_rotate_negative_ax_val_Z p l a)
    (rat_line_rotate_negative_by_val_Z p l a) /\
  rat_poly_neg_guard_Z (rat_line_rotate_negative_sum_val_Z p l a).

Definition rat_line_rotate_negative_workspace_undef_Z
  (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "ax")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "by")) **
  rat_poly_store_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "sum")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_ws")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_ws")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "sum_ws")).

Definition rat_line_rotate_negative_workspace_result_Z
  (ws : addr) (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_left"))
    (rat_line_rotate_negative_A_left_val_Z l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "A_right"))
    (rat_line_rotate_negative_A_right_val_Z l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_left"))
    (rat_line_rotate_negative_B_left_val_Z l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "B_right"))
    (rat_line_rotate_negative_B_right_val_Z l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "ax"))
    (rat_line_rotate_negative_ax_val_Z p l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "by"))
    (rat_line_rotate_negative_by_val_Z p l a) **
  rat_poly_store_Z (&(ws # "rat_line_rotate_workspace" ->ₛ "sum"))
    (rat_line_rotate_negative_sum_val_Z p l a) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_line_rotate_workspace" ->ₛ "A_ws"))
    (rat_line_rotate_negative_A_left_val_Z l a)
    (rat_line_rotate_negative_A_right_val_Z l a) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_line_rotate_workspace" ->ₛ "B_ws"))
    (rat_line_rotate_negative_B_left_val_Z l a)
    (rat_line_rotate_negative_B_right_val_Z l a) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_line_rotate_workspace" ->ₛ "sum_ws"))
    (rat_line_rotate_negative_ax_val_Z p l a)
    (rat_line_rotate_negative_by_val_Z p l a).

Definition rat_line_rotate_negative_spec_R
  (p : rat_point_val) (l : rat_line_val) (a : rat_angle_val) (r : rat_line_val) : Prop :=
  rat_line_point_on_spec_R p r /\
  rat_angle_from_lines_spec_R r l a.
