Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Reals.Reals.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_arith_pure.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Require Export SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_line_abs_lib.
Require Export SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_ellipse_abs_lib.

Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.

Record rat_parabola_val := mk_rat_parabola_val {
  rpv_vertex : rat_point_val;
  rpv_axial_scale : rat_poly_val;
  rpv_lateral_scale : rat_poly_val;
  rpv_dir_x : rat_poly_val;
  rpv_dir_y : rat_poly_val
}.

Definition rat_parabola_store_Z (p : addr) (v : rat_parabola_val) : Assertion :=
  rat_point_store_Z (&(p # "rat_parabola" ->ₛ "vertex")) (rpv_vertex v) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "axial_scale")) (rpv_axial_scale v) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "lateral_scale")) (rpv_lateral_scale v) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "dir_x")) (rpv_dir_x v) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "dir_y")) (rpv_dir_y v).

Definition rat_parabola_store_undef_Z (p : addr) : Assertion :=
  rat_point_store_undef_Z (&(p # "rat_parabola" ->ₛ "vertex")) **
  rat_poly_store_undef_Z (&(p # "rat_parabola" ->ₛ "axial_scale")) **
  rat_poly_store_undef_Z (&(p # "rat_parabola" ->ₛ "lateral_scale")) **
  rat_poly_store_undef_Z (&(p # "rat_parabola" ->ₛ "dir_x")) **
  rat_poly_store_undef_Z (&(p # "rat_parabola" ->ₛ "dir_y")).

Definition rat_parabola_from_coeffs_val_Z
  (vertex : rat_point_val)
  (axial lateral dir_x dir_y : rat_poly_val) : rat_parabola_val :=
  mk_rat_parabola_val
    (rat_point_from_coords_val_Z (rpt_x vertex) (rpt_y vertex))
    (rat_poly_copy_val_Z axial)
    (rat_poly_copy_val_Z lateral)
    (rat_poly_copy_val_Z dir_x)
    (rat_poly_copy_val_Z dir_y).

Definition rat_parabola_from_coeffs_spec_Z
  (vertex : rat_point_val)
  (axial lateral dir_x dir_y : rat_poly_val)
  (r : rat_parabola_val) : Prop :=
  rpv_vertex r = rat_point_from_coords_val_Z (rpt_x vertex) (rpt_y vertex) /\
  rpv_axial_scale r = rat_poly_copy_val_Z axial /\
  rpv_lateral_scale r = rat_poly_copy_val_Z lateral /\
  rpv_dir_x r = rat_poly_copy_val_Z dir_x /\
  rpv_dir_y r = rat_poly_copy_val_Z dir_y.

Definition rat_parabola_param_t2_val_Z (t : rat_poly_val) : rat_poly_val :=
  rat_poly_square_val_Z t.

Definition rat_parabola_param_axial_t2_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_axial_scale p) (rat_parabola_param_t2_val_Z t).

Definition rat_parabola_param_lateral_t_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_lateral_scale p) t.

Definition rat_parabola_param_axial_x_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_param_axial_t2_val_Z p t) (rpv_dir_x p).

Definition rat_parabola_param_lateral_x_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_param_lateral_t_val_Z p t) (rpv_dir_y p).

Definition rat_parabola_param_x_shift_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_parabola_param_axial_x_val_Z p t)
    (rat_parabola_param_lateral_x_val_Z p t).

Definition rat_parabola_param_out_x_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z (rpt_x (rpv_vertex p)) (rat_parabola_param_x_shift_val_Z p t).

Definition rat_parabola_param_axial_y_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_param_axial_t2_val_Z p t) (rpv_dir_y p).

Definition rat_parabola_param_lateral_y_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_param_lateral_t_val_Z p t) (rpv_dir_x p).

Definition rat_parabola_param_y_shift_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_parabola_param_axial_y_val_Z p t)
    (rat_parabola_param_lateral_y_val_Z p t).

Definition rat_parabola_param_out_y_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z (rpt_y (rpv_vertex p)) (rat_parabola_param_y_shift_val_Z p t).

Definition rat_parabola_param_point_val_Z
  (p : rat_parabola_val) (t : rat_poly_val) : rat_point_val :=
  mk_rat_point_val
    (rat_parabola_param_out_x_val_Z p t)
    (rat_parabola_param_out_y_val_Z p t).

Definition rat_parabola_param_point_guard_Z
  (p : rat_parabola_val) (t : rat_poly_val) : Prop :=
  rat_poly_square_guard_Z t /\
  rat_poly_mul_guard_Z (rpv_axial_scale p) (rat_parabola_param_t2_val_Z t) /\
  rat_poly_mul_guard_Z (rpv_lateral_scale p) t /\
  rat_poly_mul_guard_Z (rat_parabola_param_axial_t2_val_Z p t) (rpv_dir_x p) /\
  rat_poly_mul_guard_Z (rat_parabola_param_lateral_t_val_Z p t) (rpv_dir_y p) /\
  rat_poly_sub_guard_Z
    (rat_parabola_param_axial_x_val_Z p t)
    (rat_parabola_param_lateral_x_val_Z p t) /\
  rat_poly_add_guard_Z (rpt_x (rpv_vertex p)) (rat_parabola_param_x_shift_val_Z p t) /\
  rat_poly_mul_guard_Z (rat_parabola_param_axial_t2_val_Z p t) (rpv_dir_y p) /\
  rat_poly_mul_guard_Z (rat_parabola_param_lateral_t_val_Z p t) (rpv_dir_x p) /\
  rat_poly_add_guard_Z
    (rat_parabola_param_axial_y_val_Z p t)
    (rat_parabola_param_lateral_y_val_Z p t) /\
  rat_poly_add_guard_Z (rpt_y (rpv_vertex p)) (rat_parabola_param_y_shift_val_Z p t).

Definition rat_parabola_point_spec_R
  (p : rat_parabola_val) (t : rat_poly_val) (r : rat_point_val) : Prop :=
  rat_poly_eq_spec_R (rpt_x r) (rat_parabola_param_out_x_val_Z p t) /\
  rat_poly_eq_spec_R (rpt_y r) (rat_parabola_param_out_y_val_Z p t).

Definition rat_parabola_param_point_spec_R := rat_parabola_point_spec_R.

Lemma rat_parabola_param_point_spec_R_refl :
  forall p t,
    rat_parabola_param_point_spec_R p t (rat_parabola_param_point_val_Z p t).
Proof.
  intros.
  unfold rat_parabola_param_point_spec_R, rat_parabola_point_spec_R,
         rat_parabola_param_point_val_Z.
  split; intros x; reflexivity.
Qed.

Definition rat_parabola_param_workspace_undef_Z (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "t2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "axial_t2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "lateral_t")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "axial_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "lateral_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "axial_y")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "lateral_y")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "x_shift")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "y_shift")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "op_x_shift")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "op_out_x")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "op_y_shift")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "op_out_y")).

Definition rat_parabola_param_result_Z
  (ws out p t : addr) (pv : rat_parabola_val) (tv : rat_poly_val) (rv : rat_point_val)
  : Assertion :=
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "vertex" .ₛ "y"))
    (rpt_y (rpv_vertex pv)) **
  rat_poly_store_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "y_shift"))
    (rat_parabola_param_y_shift_val_Z pv tv) **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "y")) (rpt_y rv) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_parabola_param_workspace" ->ₛ "op_out_y"))
    (rpt_y (rpv_vertex pv)) (rat_parabola_param_y_shift_val_Z pv tv) **
  rat_poly_store_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "axial_y"))
    (rat_parabola_param_axial_y_val_Z pv tv) **
  rat_poly_store_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "lateral_y"))
    (rat_parabola_param_lateral_y_val_Z pv tv) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_parabola_param_workspace" ->ₛ "op_y_shift"))
    (rat_parabola_param_axial_y_val_Z pv tv)
    (rat_parabola_param_lateral_y_val_Z pv tv) **
  rat_poly_store_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "lateral_t"))
    (rat_parabola_param_lateral_t_val_Z pv tv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "dir_x")) (rpv_dir_x pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "axial_t2"))
    (rat_parabola_param_axial_t2_val_Z pv tv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "dir_y")) (rpv_dir_y pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "vertex" .ₛ "x"))
    (rpt_x (rpv_vertex pv)) **
  rat_poly_store_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "x_shift"))
    (rat_parabola_param_x_shift_val_Z pv tv) **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "x")) (rpt_x rv) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_parabola_param_workspace" ->ₛ "op_out_x"))
    (rpt_x (rpv_vertex pv)) (rat_parabola_param_x_shift_val_Z pv tv) **
  rat_poly_store_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "axial_x"))
    (rat_parabola_param_axial_x_val_Z pv tv) **
  rat_poly_store_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "lateral_x"))
    (rat_parabola_param_lateral_x_val_Z pv tv) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_parabola_param_workspace" ->ₛ "op_x_shift"))
    (rat_parabola_param_axial_x_val_Z pv tv)
    (rat_parabola_param_lateral_x_val_Z pv tv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "lateral_scale"))
    (rpv_lateral_scale pv) **
  rat_poly_store_Z t tv **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "axial_scale"))
    (rpv_axial_scale pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_param_workspace" ->ₛ "t2"))
    (rat_parabola_param_t2_val_Z tv).

Definition rat_parabola_dir_x2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rpv_dir_x p).

Definition rat_parabola_dir_y2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rpv_dir_y p).

Definition rat_parabola_dir_xy_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_x p) (rpv_dir_y p).

Definition rat_parabola_dir_norm_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_add_val_Z (rat_parabola_dir_x2_val_Z p) (rat_parabola_dir_y2_val_Z p).

Definition rat_parabola_dir_norm2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_parabola_dir_norm_val_Z p).

Definition rat_parabola_axial_dir_norm_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_axial_scale p) (rat_parabola_dir_norm_val_Z p).

Definition rat_parabola_lateral2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rpv_lateral_scale p).

Definition rat_parabola_lateral_norm2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_lateral2_val_Z p) (rat_parabola_dir_norm2_val_Z p).

Definition rat_parabola_vertex_dot_x_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_x p) (rpt_x (rpv_vertex p)).

Definition rat_parabola_vertex_dot_y_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_y p) (rpt_y (rpv_vertex p)).

Definition rat_parabola_vertex_dot_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_add_val_Z (rat_parabola_vertex_dot_x_val_Z p) (rat_parabola_vertex_dot_y_val_Z p).

Definition rat_parabola_vertex_cross_x_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_y p) (rpt_x (rpv_vertex p)).

Definition rat_parabola_vertex_cross_y_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_x p) (rpt_y (rpv_vertex p)).

Definition rat_parabola_vertex_cross_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rat_parabola_vertex_cross_x_val_Z p) (rat_parabola_vertex_cross_y_val_Z p).

Definition rat_parabola_vertex_cross2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_parabola_vertex_cross_val_Z p).

Definition rat_parabola_raw_A_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_dir_y2_val_Z p).

Definition rat_parabola_raw_b_base_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_dir_xy_val_Z p).

Definition rat_parabola_raw_b_twice_val_Z
  (p : rat_parabola_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z two (rat_parabola_raw_b_base_val_Z p).

Definition rat_parabola_raw_B_val_Z (p : rat_parabola_val) (zero two : rat_poly_val) : rat_poly_val :=
  rat_poly_sub_val_Z zero (rat_parabola_raw_b_twice_val_Z p two).

Definition rat_parabola_raw_C_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_dir_x2_val_Z p).

Definition rat_parabola_raw_d_left_seed_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_y p).

Definition rat_parabola_raw_d_left_core_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_raw_d_left_seed_val_Z p) (rat_parabola_vertex_cross_val_Z p).

Definition rat_parabola_raw_d_left_twice_val_Z
  (p : rat_parabola_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z two (rat_parabola_raw_d_left_core_val_Z p).

Definition rat_parabola_raw_d_left_val_Z
  (p : rat_parabola_val) (zero two : rat_poly_val) : rat_poly_val :=
  rat_poly_sub_val_Z zero (rat_parabola_raw_d_left_twice_val_Z p two).

Definition rat_parabola_raw_d_right_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_lateral_norm2_val_Z p) (rpv_dir_x p).

Definition rat_parabola_raw_D_val_Z (p : rat_parabola_val) (zero two : rat_poly_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_parabola_raw_d_left_val_Z p zero two)
    (rat_parabola_raw_d_right_val_Z p).

Definition rat_parabola_raw_e_left_seed_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_x p).

Definition rat_parabola_raw_e_left_core_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_raw_e_left_seed_val_Z p) (rat_parabola_vertex_cross_val_Z p).

Definition rat_parabola_raw_e_left_val_Z
  (p : rat_parabola_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z two (rat_parabola_raw_e_left_core_val_Z p).

Definition rat_parabola_raw_e_right_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_lateral_norm2_val_Z p) (rpv_dir_y p).

Definition rat_parabola_raw_E_val_Z (p : rat_parabola_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_parabola_raw_e_left_val_Z p two)
    (rat_parabola_raw_e_right_val_Z p).

Definition rat_parabola_raw_f_left_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_vertex_cross2_val_Z p).

Definition rat_parabola_raw_f_right_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_parabola_lateral_norm2_val_Z p) (rat_parabola_vertex_dot_val_Z p).

Definition rat_parabola_raw_F_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_parabola_raw_f_left_val_Z p)
    (rat_parabola_raw_f_right_val_Z p).

Definition rat_parabola_conic_coeffs_val_Z
  (p : rat_parabola_val) (zero two : rat_poly_val) : rat_conic_val :=
  mk_rat_conic_val
    (rat_parabola_raw_A_val_Z p)
    (rat_parabola_raw_B_val_Z p zero two)
    (rat_parabola_raw_C_val_Z p)
    (rat_parabola_raw_D_val_Z p zero two)
    (rat_parabola_raw_E_val_Z p two)
    (rat_parabola_raw_F_val_Z p).

Definition rat_parabola_conic_coeffs_spec_R
  (p : rat_parabola_val) (zero two : rat_poly_val) (r : rat_conic_val) : Prop :=
  rat_poly_eq_spec_R (recv_A r) (rat_parabola_raw_A_val_Z p) /\
  rat_poly_eq_spec_R (recv_B r) (rat_parabola_raw_B_val_Z p zero two) /\
  rat_poly_eq_spec_R (recv_C r) (rat_parabola_raw_C_val_Z p) /\
  rat_poly_eq_spec_R (recv_D r) (rat_parabola_raw_D_val_Z p zero two) /\
  rat_poly_eq_spec_R (recv_E r) (rat_parabola_raw_E_val_Z p two) /\
  rat_poly_eq_spec_R (recv_F r) (rat_parabola_raw_F_val_Z p).

Lemma rat_parabola_conic_coeffs_spec_R_refl :
  forall p zero two,
    rat_parabola_conic_coeffs_spec_R p zero two
      (rat_parabola_conic_coeffs_val_Z p zero two).
Proof.
  intros.
  unfold rat_parabola_conic_coeffs_spec_R, rat_parabola_conic_coeffs_val_Z.
  repeat split; intros x; reflexivity.
Qed.

Definition rat_parabola_conic_coeffs_guard_Z
  (p : rat_parabola_val) (zero two : rat_poly_val) : Prop :=
  rat_poly_zero_spec_R' zero /\
  rat_poly_two_spec_R two /\
  rat_poly_square_guard_Z (rpv_dir_x p) /\
  rat_poly_square_guard_Z (rpv_dir_y p) /\
  rat_poly_mul_guard_Z (rpv_dir_x p) (rpv_dir_y p) /\
  rat_poly_add_guard_Z (rat_parabola_dir_x2_val_Z p) (rat_parabola_dir_y2_val_Z p) /\
  rat_poly_square_guard_Z (rat_parabola_dir_norm_val_Z p) /\
  rat_poly_mul_guard_Z (rpv_axial_scale p) (rat_parabola_dir_norm_val_Z p) /\
  rat_poly_square_guard_Z (rpv_lateral_scale p) /\
  rat_poly_mul_guard_Z (rat_parabola_lateral2_val_Z p) (rat_parabola_dir_norm2_val_Z p) /\
  rat_poly_mul_guard_Z (rpv_dir_x p) (rpt_x (rpv_vertex p)) /\
  rat_poly_mul_guard_Z (rpv_dir_y p) (rpt_y (rpv_vertex p)) /\
  rat_poly_add_guard_Z (rat_parabola_vertex_dot_x_val_Z p) (rat_parabola_vertex_dot_y_val_Z p) /\
  rat_poly_mul_guard_Z (rpv_dir_y p) (rpt_x (rpv_vertex p)) /\
  rat_poly_mul_guard_Z (rpv_dir_x p) (rpt_y (rpv_vertex p)) /\
  rat_poly_sub_guard_Z (rat_parabola_vertex_cross_x_val_Z p) (rat_parabola_vertex_cross_y_val_Z p) /\
  rat_poly_square_guard_Z (rat_parabola_vertex_cross_val_Z p) /\
  rat_poly_mul_guard_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_dir_y2_val_Z p) /\
  rat_poly_mul_guard_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_dir_xy_val_Z p) /\
  rat_poly_mul_guard_Z two
    (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_dir_xy_val_Z p)) /\
  rat_poly_sub_guard_Z zero
    (rat_poly_mul_val_Z two
       (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_dir_xy_val_Z p))) /\
  rat_poly_mul_guard_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_dir_x2_val_Z p) /\
  rat_poly_mul_guard_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_y p) /\
  rat_poly_mul_guard_Z
    (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_y p))
    (rat_parabola_vertex_cross_val_Z p) /\
  rat_poly_mul_guard_Z two
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_y p))
       (rat_parabola_vertex_cross_val_Z p)) /\
  rat_poly_sub_guard_Z zero
    (rat_poly_mul_val_Z two
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_y p))
          (rat_parabola_vertex_cross_val_Z p))) /\
  rat_poly_mul_guard_Z (rat_parabola_lateral_norm2_val_Z p) (rpv_dir_x p) /\
  rat_poly_sub_guard_Z
    (rat_poly_sub_val_Z zero
       (rat_poly_mul_val_Z two
          (rat_poly_mul_val_Z
             (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_y p))
             (rat_parabola_vertex_cross_val_Z p))))
    (rat_poly_mul_val_Z (rat_parabola_lateral_norm2_val_Z p) (rpv_dir_x p)) /\
  rat_poly_mul_guard_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_x p) /\
  rat_poly_mul_guard_Z
    (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_x p))
    (rat_parabola_vertex_cross_val_Z p) /\
  rat_poly_mul_guard_Z two
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_x p))
       (rat_parabola_vertex_cross_val_Z p)) /\
  rat_poly_mul_guard_Z (rat_parabola_lateral_norm2_val_Z p) (rpv_dir_y p) /\
  rat_poly_sub_guard_Z
    (rat_poly_mul_val_Z two
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rpv_dir_x p))
          (rat_parabola_vertex_cross_val_Z p)))
    (rat_poly_mul_val_Z (rat_parabola_lateral_norm2_val_Z p) (rpv_dir_y p)) /\
  rat_poly_mul_guard_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_vertex_cross2_val_Z p) /\
  rat_poly_mul_guard_Z (rat_parabola_lateral_norm2_val_Z p) (rat_parabola_vertex_dot_val_Z p) /\
  rat_poly_add_guard_Z
    (rat_poly_mul_val_Z (rat_parabola_axial_dir_norm_val_Z p) (rat_parabola_vertex_cross2_val_Z p))
    (rat_poly_mul_val_Z (rat_parabola_lateral_norm2_val_Z p) (rat_parabola_vertex_dot_val_Z p)).

Definition rat_parabola_conic_workspace_undef_Z (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_x2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_y2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_xy")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_norm")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_norm2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "axial_dir_norm")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "lateral2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "lateral_norm2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_dot_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_dot_y")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_dot")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_cross_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_cross_y")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_cross")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_cross2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_b_base")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_b_twice")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_left_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_left_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_left_twice")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_e_left_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_e_left_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_e_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_e_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_f_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_f_right")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_dir_norm")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_vertex_dot")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_vertex_cross")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_b")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_d_left")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_d")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_e")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_f")).

Definition rat_parabola_conic_coeffs_result_Z
  (ws out p zero two : addr)
  (pv : rat_parabola_val) (zerov twov : rat_poly_val) (rv : rat_conic_val)
  : Assertion :=
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_f_left"))
    (rat_parabola_raw_f_left_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_f_right"))
    (rat_parabola_raw_f_right_val_Z pv) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "F")) (recv_F rv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_f"))
    (rat_parabola_raw_f_left_val_Z pv) (rat_parabola_raw_f_right_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "lateral_norm2"))
    (rat_parabola_lateral_norm2_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_dot"))
    (rat_parabola_vertex_dot_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "axial_dir_norm"))
    (rat_parabola_axial_dir_norm_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_cross2"))
    (rat_parabola_vertex_cross2_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_e_left"))
    (rat_parabola_raw_e_left_val_Z pv twov) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_e_right"))
    (rat_parabola_raw_e_right_val_Z pv) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "E")) (recv_E rv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_e"))
    (rat_parabola_raw_e_left_val_Z pv twov)
    (rat_parabola_raw_e_right_val_Z pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "dir_y")) (rpv_dir_y pv) **
  rat_poly_store_Z two twov **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_e_left_core"))
    (rat_parabola_raw_e_left_core_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_e_left_seed"))
    (rat_parabola_raw_e_left_seed_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_cross"))
    (rat_parabola_vertex_cross_val_Z pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "dir_x")) (rpv_dir_x pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_left"))
    (rat_parabola_raw_d_left_val_Z pv zerov twov) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_right"))
    (rat_parabola_raw_d_right_val_Z pv) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "D")) (recv_D rv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_d"))
    (rat_parabola_raw_d_left_val_Z pv zerov twov)
    (rat_parabola_raw_d_right_val_Z pv) **
  rat_poly_store_Z zero zerov **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_left_twice"))
    (rat_parabola_raw_d_left_twice_val_Z pv twov) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_d_left"))
    zerov (rat_parabola_raw_d_left_twice_val_Z pv twov) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_left_core"))
    (rat_parabola_raw_d_left_core_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_d_left_seed"))
    (rat_parabola_raw_d_left_seed_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_x2"))
    (rat_parabola_dir_x2_val_Z pv) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "C")) (recv_C rv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_b_twice"))
    (rat_parabola_raw_b_twice_val_Z pv twov) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "B")) (recv_B rv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_raw_b"))
    zerov (rat_parabola_raw_b_twice_val_Z pv twov) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "raw_b_base"))
    (rat_parabola_raw_b_base_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_xy"))
    (rat_parabola_dir_xy_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_y2"))
    (rat_parabola_dir_y2_val_Z pv) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "A")) (recv_A rv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_cross_x"))
    (rat_parabola_vertex_cross_x_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_cross_y"))
    (rat_parabola_vertex_cross_y_val_Z pv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_vertex_cross"))
    (rat_parabola_vertex_cross_x_val_Z pv)
    (rat_parabola_vertex_cross_y_val_Z pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "vertex" .ₛ "y"))
    (rpt_y (rpv_vertex pv)) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "vertex" .ₛ "x"))
    (rpt_x (rpv_vertex pv)) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_dot_x"))
    (rat_parabola_vertex_dot_x_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "vertex_dot_y"))
    (rat_parabola_vertex_dot_y_val_Z pv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_vertex_dot"))
    (rat_parabola_vertex_dot_x_val_Z pv)
    (rat_parabola_vertex_dot_y_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "lateral2"))
    (rat_parabola_lateral2_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_norm2"))
    (rat_parabola_dir_norm2_val_Z pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "lateral_scale"))
    (rpv_lateral_scale pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "axial_scale"))
    (rpv_axial_scale pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "dir_norm"))
    (rat_parabola_dir_norm_val_Z pv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_parabola_conic_coeffs_workspace" ->ₛ "op_dir_norm"))
    (rat_parabola_dir_x2_val_Z pv)
    (rat_parabola_dir_y2_val_Z pv).
