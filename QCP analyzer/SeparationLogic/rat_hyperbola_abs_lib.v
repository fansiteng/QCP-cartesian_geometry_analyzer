Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Reals.Reals.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_arith_pure.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_line_abs_lib.

Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.

Record rat_hyperbola_val := mk_rat_hyperbola_val {
  rhv_center : rat_point_val;
  rhv_real_scale : rat_poly_val;
  rhv_imag_scale : rat_poly_val;
  rhv_dir_x : rat_poly_val;
  rhv_dir_y : rat_poly_val
}.

Record rat_conic_val := mk_rat_conic_val {
  recv_A : rat_poly_val;
  recv_B : rat_poly_val;
  recv_C : rat_poly_val;
  recv_D : rat_poly_val;
  recv_E : rat_poly_val;
  recv_F : rat_poly_val
}.

Record rat_hyperbola_param_workspace_val := mk_rat_hyperbola_param_workspace_val {
  rhpw_t2 : rat_poly_val;
  rhpw_one_plus_t2 : rat_poly_val;
  rhpw_one_minus_t2 : rat_poly_val;
  rhpw_two_t : rat_poly_val;
  rhpw_alpha : rat_poly_val;
  rhpw_beta : rat_poly_val;
  rhpw_real_alpha : rat_poly_val;
  rhpw_imag_beta : rat_poly_val;
  rhpw_real_x : rat_poly_val;
  rhpw_imag_x : rat_poly_val;
  rhpw_real_y : rat_poly_val;
  rhpw_imag_y : rat_poly_val;
  rhpw_x_shift : rat_poly_val;
  rhpw_y_shift : rat_poly_val;
  rhpw_one_plus_t2_ws : rat_poly_workspace_val;
  rhpw_one_minus_t2_ws : rat_poly_workspace_val;
  rhpw_x_shift_ws : rat_poly_workspace_val;
  rhpw_out_x_ws : rat_poly_workspace_val;
  rhpw_y_shift_ws : rat_poly_workspace_val;
  rhpw_out_y_ws : rat_poly_workspace_val
}.

Record rat_hyperbola_missed_point_workspace_val := mk_rat_hyperbola_missed_point_workspace_val {
  rhmw_real_x : rat_poly_val;
  rhmw_real_y : rat_poly_val;
  rhmw_out_x_ws : rat_poly_workspace_val;
  rhmw_out_y_ws : rat_poly_workspace_val
}.

Record rat_hyperbola_conic_coeffs_workspace_val := mk_rat_hyperbola_conic_coeffs_workspace_val {
  rhcw_real2 : rat_poly_val;
  rhcw_imag2 : rat_poly_val;
  rhcw_dir_x2 : rat_poly_val;
  rhcw_dir_y2 : rat_poly_val;
  rhcw_dir_xy : rat_poly_val;
  rhcw_dir_norm : rat_poly_val;
  rhcw_dir_norm2 : rat_poly_val;
  rhcw_center_dot_x : rat_poly_val;
  rhcw_center_dot_y : rat_poly_val;
  rhcw_center_dot : rat_poly_val;
  rhcw_neg_center_dot : rat_poly_val;
  rhcw_center_cross_x : rat_poly_val;
  rhcw_center_cross_y : rat_poly_val;
  rhcw_center_cross : rat_poly_val;
  rhcw_neg_center_dot2 : rat_poly_val;
  rhcw_center_cross2 : rat_poly_val;
  rhcw_tmp1 : rat_poly_val;
  rhcw_tmp2 : rat_poly_val;
  rhcw_tmp3 : rat_poly_val;
  rhcw_tmp4 : rat_poly_val;
  rhcw_raw_c_left : rat_poly_val;
  rhcw_raw_c_right : rat_poly_val;
  rhcw_raw_d_left_seed : rat_poly_val;
  rhcw_raw_d_left_core : rat_poly_val;
  rhcw_raw_d_left : rat_poly_val;
  rhcw_raw_d_right_seed : rat_poly_val;
  rhcw_raw_d_right_core : rat_poly_val;
  rhcw_raw_e_left_seed : rat_poly_val;
  rhcw_raw_e_left_core : rat_poly_val;
  rhcw_raw_e_left : rat_poly_val;
  rhcw_raw_e_right_seed : rat_poly_val;
  rhcw_raw_e_right_core : rat_poly_val;
  rhcw_raw_f_left1 : rat_poly_val;
  rhcw_raw_f_left2 : rat_poly_val;
  rhcw_raw_f_left : rat_poly_val;
  rhcw_raw_f_scale : rat_poly_val;
  rhcw_raw_f_tail : rat_poly_val;
  rhcw_dir_norm_ws : rat_poly_workspace_val;
  rhcw_center_dot_ws : rat_poly_workspace_val;
  rhcw_center_cross_ws : rat_poly_workspace_val;
  rhcw_raw_a_ws : rat_poly_workspace_val;
  rhcw_raw_b_base_ws : rat_poly_workspace_val;
  rhcw_raw_c_ws : rat_poly_workspace_val;
  rhcw_raw_d_ws : rat_poly_workspace_val;
  rhcw_raw_e_ws : rat_poly_workspace_val;
  rhcw_raw_f_left_ws : rat_poly_workspace_val;
  rhcw_raw_f_ws : rat_poly_workspace_val
}.

Definition rat_poly_one_val_Z : rat_poly_val :=
  rat_poly_from_arrays_val_Z (1 :: nil) (1 :: nil).

Definition rat_poly_two_val_Z : rat_poly_val :=
  rat_poly_from_arrays_val_Z (2 :: nil) (1 :: nil).

Definition rat_poly_zero_val_Z : rat_poly_val :=
  rat_poly_from_arrays_val_Z (0 :: nil) (1 :: nil).

Definition rat_poly_minus_one_val_Z : rat_poly_val :=
  rat_poly_neg_val_Z rat_poly_one_val_Z.

Definition rat_poly_one_spec_Z (one : rat_poly_val) : Prop :=
  rat_poly_from_arrays_spec_Z (1 :: nil) (1 :: nil) one.

Definition rat_poly_two_spec_Z (two : rat_poly_val) : Prop :=
  rat_poly_from_arrays_spec_Z (2 :: nil) (1 :: nil) two.

Definition rat_poly_one_spec_R (one : rat_poly_val) : Prop :=
  rat_poly_eq_spec_R one rat_poly_one_val_Z.

Definition rat_poly_two_spec_R (two : rat_poly_val) : Prop :=
  rat_poly_eq_spec_R two rat_poly_two_val_Z.

Definition rat_poly_zero_spec_R' (zero : rat_poly_val) : Prop :=
  rat_poly_eq_spec_R zero rat_poly_zero_val_Z.

Definition rat_poly_minus_one_spec_R (minus_one : rat_poly_val) : Prop :=
  rat_poly_eq_spec_R minus_one rat_poly_minus_one_val_Z.

Definition rat_hyperbola_store_Z (p : addr) (e : rat_hyperbola_val) : Assertion :=
  rat_point_store_Z (&(p # "rat_hyperbola" ->ₛ "center")) (rhv_center e) **
  rat_poly_store_Z (&(p # "rat_hyperbola" ->ₛ "real_scale")) (rhv_real_scale e) **
  rat_poly_store_Z (&(p # "rat_hyperbola" ->ₛ "imag_scale")) (rhv_imag_scale e) **
  rat_poly_store_Z (&(p # "rat_hyperbola" ->ₛ "dir_x")) (rhv_dir_x e) **
  rat_poly_store_Z (&(p # "rat_hyperbola" ->ₛ "dir_y")) (rhv_dir_y e).

Definition rat_conic_store_Z (p : addr) (c : rat_conic_val) : Assertion :=
  rat_poly_store_Z (&(p # "rat_conic" ->ₛ "A")) (recv_A c) **
  rat_poly_store_Z (&(p # "rat_conic" ->ₛ "B")) (recv_B c) **
  rat_poly_store_Z (&(p # "rat_conic" ->ₛ "C")) (recv_C c) **
  rat_poly_store_Z (&(p # "rat_conic" ->ₛ "D")) (recv_D c) **
  rat_poly_store_Z (&(p # "rat_conic" ->ₛ "E")) (recv_E c) **
  rat_poly_store_Z (&(p # "rat_conic" ->ₛ "F")) (recv_F c).

Definition rat_hyperbola_from_coeffs_val_Z
  (center : rat_point_val)
  (real_scale imag_scale dir_x dir_y : rat_poly_val) : rat_hyperbola_val :=
  mk_rat_hyperbola_val
    (rat_point_from_coords_val_Z (rpt_x center) (rpt_y center))
    (rat_poly_copy_val_Z real_scale)
    (rat_poly_copy_val_Z imag_scale)
    (rat_poly_copy_val_Z dir_x)
    (rat_poly_copy_val_Z dir_y).

Definition rat_hyperbola_from_coeffs_spec_Z
  (center : rat_point_val)
  (real_scale imag_scale dir_x dir_y : rat_poly_val)
  (r : rat_hyperbola_val) : Prop :=
  rhv_center r = rat_point_from_coords_val_Z (rpt_x center) (rpt_y center) /\
  rhv_real_scale r = rat_poly_copy_val_Z real_scale /\
  rhv_imag_scale r = rat_poly_copy_val_Z imag_scale /\
  rhv_dir_x r = rat_poly_copy_val_Z dir_x /\
  rhv_dir_y r = rat_poly_copy_val_Z dir_y.

Definition rat_hyperbola_store_undef_Z (p : addr) : Assertion :=
  rat_point_store_undef_Z (&(p # "rat_hyperbola" ->ₛ "center")) **
  rat_poly_store_undef_Z (&(p # "rat_hyperbola" ->ₛ "real_scale")) **
  rat_poly_store_undef_Z (&(p # "rat_hyperbola" ->ₛ "imag_scale")) **
  rat_poly_store_undef_Z (&(p # "rat_hyperbola" ->ₛ "dir_x")) **
  rat_poly_store_undef_Z (&(p # "rat_hyperbola" ->ₛ "dir_y")).

Definition rat_conic_store_undef_Z (p : addr) : Assertion :=
  rat_poly_store_undef_Z (&(p # "rat_conic" ->ₛ "A")) **
  rat_poly_store_undef_Z (&(p # "rat_conic" ->ₛ "B")) **
  rat_poly_store_undef_Z (&(p # "rat_conic" ->ₛ "C")) **
  rat_poly_store_undef_Z (&(p # "rat_conic" ->ₛ "D")) **
  rat_poly_store_undef_Z (&(p # "rat_conic" ->ₛ "E")) **
  rat_poly_store_undef_Z (&(p # "rat_conic" ->ₛ "F")).

Definition rat_hyperbola_param_t2_val_Z (t : rat_poly_val) : rat_poly_val :=
  rat_poly_square_val_Z t.

Definition rat_hyperbola_param_one_plus_t2_val_Z
  (t one : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z one (rat_hyperbola_param_t2_val_Z t).

Definition rat_hyperbola_param_one_minus_t2_val_Z
  (t one : rat_poly_val) : rat_poly_val :=
  rat_poly_sub_val_Z one (rat_hyperbola_param_t2_val_Z t).

Definition rat_hyperbola_param_two_t_val_Z
  (t two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z two t.

Definition rat_hyperbola_param_alpha_val_Z
  (t one : rat_poly_val) : rat_poly_val :=
  rat_poly_div_val_Z
    (rat_hyperbola_param_one_plus_t2_val_Z t one)
    (rat_hyperbola_param_one_minus_t2_val_Z t one).

Definition rat_hyperbola_param_beta_val_Z
  (t one two : rat_poly_val) : rat_poly_val :=
  rat_poly_div_val_Z
    (rat_hyperbola_param_two_t_val_Z t two)
    (rat_hyperbola_param_one_minus_t2_val_Z t one).

Definition rat_hyperbola_param_real_alpha_val_Z
  (e : rat_hyperbola_val) (t one : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_param_alpha_val_Z t one)
    (rhv_real_scale e).

Definition rat_hyperbola_param_imag_beta_val_Z
  (e : rat_hyperbola_val) (t one two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_param_beta_val_Z t one two)
    (rhv_imag_scale e).

Definition rat_hyperbola_param_real_x_val_Z
  (e : rat_hyperbola_val) (t one : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_param_real_alpha_val_Z e t one)
    (rhv_dir_x e).

Definition rat_hyperbola_param_imag_x_val_Z
  (e : rat_hyperbola_val) (t one two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_param_imag_beta_val_Z e t one two)
    (rhv_dir_y e).

Definition rat_hyperbola_param_x_shift_val_Z
  (e : rat_hyperbola_val) (t one two : rat_poly_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_hyperbola_param_real_x_val_Z e t one)
    (rat_hyperbola_param_imag_x_val_Z e t one two).

Definition rat_hyperbola_param_out_x_val_Z
  (e : rat_hyperbola_val) (t one two : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rpt_x (rhv_center e))
    (rat_hyperbola_param_x_shift_val_Z e t one two).

Definition rat_hyperbola_param_real_y_val_Z
  (e : rat_hyperbola_val) (t one : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_param_real_alpha_val_Z e t one)
    (rhv_dir_y e).

Definition rat_hyperbola_param_imag_y_val_Z
  (e : rat_hyperbola_val) (t one two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_param_imag_beta_val_Z e t one two)
    (rhv_dir_x e).

Definition rat_hyperbola_param_y_shift_val_Z
  (e : rat_hyperbola_val) (t one two : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_hyperbola_param_real_y_val_Z e t one)
    (rat_hyperbola_param_imag_y_val_Z e t one two).

Definition rat_hyperbola_param_out_y_val_Z
  (e : rat_hyperbola_val) (t one two : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rpt_y (rhv_center e))
    (rat_hyperbola_param_y_shift_val_Z e t one two).

Definition rat_hyperbola_unit_sum_val_Z
  (alpha beta : rat_poly_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_poly_square_val_Z alpha)
    (rat_poly_square_val_Z beta).

Definition rat_hyperbola_affine_x_val_Z
  (e : rat_hyperbola_val) (alpha beta : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rpt_x (rhv_center e))
    (rat_poly_sub_val_Z
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z alpha (rhv_real_scale e))
          (rhv_dir_x e))
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z beta (rhv_imag_scale e))
          (rhv_dir_y e))).

Definition rat_hyperbola_affine_y_val_Z
  (e : rat_hyperbola_val) (alpha beta : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rpt_y (rhv_center e))
    (rat_poly_add_val_Z
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z alpha (rhv_real_scale e))
          (rhv_dir_y e))
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z beta (rhv_imag_scale e))
          (rhv_dir_x e))).

Definition rat_hyperbola_unit_spec_R
  (alpha beta : rat_poly_val) : Prop :=
  rat_poly_eq_spec_R
    (rat_hyperbola_unit_sum_val_Z alpha beta)
    rat_poly_one_val_Z.

Definition rat_hyperbola_affine_point_spec_R
  (e : rat_hyperbola_val)
  (alpha beta : rat_poly_val)
  (r : rat_point_val) : Prop :=
  rat_poly_eq_spec_R (rpt_x r) (rat_hyperbola_affine_x_val_Z e alpha beta) /\
  rat_poly_eq_spec_R (rpt_y r) (rat_hyperbola_affine_y_val_Z e alpha beta).

Definition rat_hyperbola_point_spec_R
  (e : rat_hyperbola_val)
  (alpha beta : rat_poly_val)
  (r : rat_point_val) : Prop :=
  rat_hyperbola_unit_spec_R alpha beta /\
  rat_hyperbola_affine_point_spec_R e alpha beta r.

Definition rat_hyperbola_curve_point_spec_R
  (e : rat_hyperbola_val) (r : rat_point_val) : Prop :=
  exists alpha beta : rat_poly_val,
    rat_hyperbola_point_spec_R e alpha beta r.

Definition rat_hyperbola_param_point_val_Z
  (e : rat_hyperbola_val)
  (t one two : rat_poly_val) : rat_point_val :=
  mk_rat_point_val
    (rat_hyperbola_param_out_x_val_Z e t one two)
    (rat_hyperbola_param_out_y_val_Z e t one two).

Definition rat_hyperbola_param_point_guard_Z
  (e : rat_hyperbola_val) (t one two : rat_poly_val) : Prop :=
  rat_poly_one_spec_Z one /\
  rat_poly_two_spec_Z two /\
  rat_poly_square_guard_Z t /\
  rat_poly_add_guard_Z one (rat_hyperbola_param_t2_val_Z t) /\
  rat_poly_sub_guard_Z one (rat_hyperbola_param_t2_val_Z t) /\
  rat_poly_mul_guard_Z two t /\
  rat_poly_div_guard_Z
    (rat_hyperbola_param_one_plus_t2_val_Z t one)
    (rat_hyperbola_param_one_minus_t2_val_Z t one) /\
  rat_poly_div_guard_Z
    (rat_hyperbola_param_two_t_val_Z t two)
    (rat_hyperbola_param_one_minus_t2_val_Z t one) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_param_alpha_val_Z t one)
    (rhv_real_scale e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_param_beta_val_Z t one two)
    (rhv_imag_scale e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_param_real_alpha_val_Z e t one)
    (rhv_dir_x e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_param_imag_beta_val_Z e t one two)
    (rhv_dir_y e) /\
  rat_poly_sub_guard_Z
    (rat_hyperbola_param_real_x_val_Z e t one)
    (rat_hyperbola_param_imag_x_val_Z e t one two) /\
  rat_poly_add_guard_Z
    (rpt_x (rhv_center e))
    (rat_hyperbola_param_x_shift_val_Z e t one two) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_param_real_alpha_val_Z e t one)
    (rhv_dir_y e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_param_imag_beta_val_Z e t one two)
    (rhv_dir_x e) /\
  rat_poly_add_guard_Z
    (rat_hyperbola_param_real_y_val_Z e t one)
    (rat_hyperbola_param_imag_y_val_Z e t one two) /\
  rat_poly_add_guard_Z
    (rpt_y (rhv_center e))
    (rat_hyperbola_param_y_shift_val_Z e t one two).

Definition rat_hyperbola_param_point_shape_spec_R
  (e : rat_hyperbola_val)
  (t one two : rat_poly_val)
  (r : rat_point_val) : Prop :=
  rat_poly_one_spec_R one /\
  rat_poly_two_spec_R two /\
  rat_hyperbola_point_spec_R
    e
    (rat_hyperbola_param_alpha_val_Z t one)
    (rat_hyperbola_param_beta_val_Z t one two)
    r.

Definition rat_hyperbola_missed_real_x_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rhv_real_scale e) (rhv_dir_x e).

Definition rat_hyperbola_missed_real_y_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rhv_real_scale e) (rhv_dir_y e).

Definition rat_hyperbola_missed_out_x_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_x (rhv_center e)) (rat_hyperbola_missed_real_x_val_Z e).

Definition rat_hyperbola_missed_out_y_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_y (rhv_center e)) (rat_hyperbola_missed_real_y_val_Z e).

Definition rat_hyperbola_missed_point_val_Z
  (e : rat_hyperbola_val) : rat_point_val :=
  mk_rat_point_val
    (rat_hyperbola_missed_out_x_val_Z e)
    (rat_hyperbola_missed_out_y_val_Z e).

Definition rat_hyperbola_missed_point_guard_Z
  (e : rat_hyperbola_val) : Prop :=
  rat_poly_mul_guard_Z (rhv_real_scale e) (rhv_dir_x e) /\
  rat_poly_mul_guard_Z (rhv_real_scale e) (rhv_dir_y e) /\
  rat_poly_sub_guard_Z
    (rpt_x (rhv_center e))
    (rat_hyperbola_missed_real_x_val_Z e) /\
  rat_poly_sub_guard_Z
    (rpt_y (rhv_center e))
    (rat_hyperbola_missed_real_y_val_Z e).

Definition rat_hyperbola_missed_point_shape_spec_R
  (e : rat_hyperbola_val) (r : rat_point_val) : Prop :=
  rat_hyperbola_point_spec_R
    e
    rat_poly_minus_one_val_Z
    rat_poly_zero_val_Z
    r /\
  rat_poly_eq_spec_R (rpt_x r) (rat_hyperbola_missed_out_x_val_Z e) /\
  rat_poly_eq_spec_R (rpt_y r) (rat_hyperbola_missed_out_y_val_Z e).

Definition rat_hyperbola_covered_point_spec_R
  (e : rat_hyperbola_val) (r : rat_point_val) : Prop :=
  (exists t one two : rat_poly_val,
      rat_hyperbola_param_point_shape_spec_R e t one two r) \/
  rat_hyperbola_missed_point_shape_spec_R e r.

Definition rat_hyperbola_complete_spec_R
  (e : rat_hyperbola_val) : Prop :=
  forall r : rat_point_val,
    rat_hyperbola_curve_point_spec_R e r <->
    rat_hyperbola_covered_point_spec_R e r.

Definition rat_hyperbola_param_point_spec_R
  (e : rat_hyperbola_val)
  (t one two : rat_poly_val)
  (r : rat_point_val) : Prop :=
  rat_hyperbola_param_point_shape_spec_R e t one two r.

Definition rat_hyperbola_missed_point_spec_R
  (e : rat_hyperbola_val) (r : rat_point_val) : Prop :=
  rat_hyperbola_missed_point_shape_spec_R e r.

Lemma rat_hyperbola_param_unit_from_rat_poly_specs :
  forall t t2 one_plus one_minus two_t alpha beta alpha2 beta2 diff,
    rat_poly_square_spec_R t t2 ->
    rat_poly_add_spec_R rat_poly_one_val_Z t2 one_plus ->
    rat_poly_sub_spec_R rat_poly_one_val_Z t2 one_minus ->
    rat_poly_mul_spec_R rat_poly_two_val_Z t two_t ->
    rat_poly_div_spec_R one_plus one_minus alpha ->
    rat_poly_div_spec_R two_t one_minus beta ->
    rat_poly_square_spec_R alpha alpha2 ->
    rat_poly_square_spec_R beta beta2 ->
    rat_poly_sub_spec_R alpha2 beta2 diff ->
    rat_poly_eq_spec_R diff rat_poly_one_val_Z.
Proof.
  intros t t2 one_plus one_minus two_t alpha beta alpha2 beta2 diff
         Ht2 Hplus Hminus Htwot Halpha Hbeta Halpha2 Hbeta2 Hdiff.
  unfold rat_poly_eq_spec_R in *.
  unfold rat_poly_one_val_Z, rat_poly_two_val_Z, rat_poly_from_arrays_val_Z in *.
  unfold rat_poly_square_spec_R, rat_poly_sub_spec_R, rat_poly_add_spec_R,
         rat_poly_mul_spec_R, rat_poly_div_spec_R in *.
  intro x.
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end.
  repeat match goal with
  | H : forall x0 : R, _ |- _ => specialize (H x)
  end.
  simpl in *.
  repeat match goal with
  | H : poly_eval_R (rpv_num ?r) x = ?rhs
      |- context[poly_eval_R (rpv_num ?r) x] => rewrite H
  | H : poly_eval_R (rpv_den ?r) x = ?rhs
      |- context[poly_eval_R (rpv_den ?r) x] => rewrite H
  end.
  set (tn := poly_eval_R (rpv_num t) x).
  set (td := poly_eval_R (rpv_den t) x).
  ring.
Qed.

Lemma rat_hyperbola_param_unit_spec_R_refl : forall t,
  rat_hyperbola_unit_spec_R
    (rat_hyperbola_param_alpha_val_Z t rat_poly_one_val_Z)
    (rat_hyperbola_param_beta_val_Z t rat_poly_one_val_Z rat_poly_two_val_Z).
Proof.
  intros t.
  unfold rat_hyperbola_unit_spec_R, rat_hyperbola_unit_sum_val_Z.
  eapply rat_hyperbola_param_unit_from_rat_poly_specs.
  - apply rat_poly_square_val_Z_spec_uncond.
  - apply rat_poly_add_val_Z_spec_uncond.
  - apply rat_poly_sub_val_Z_spec_uncond.
  - apply rat_poly_mul_val_Z_spec_uncond.
  - apply rat_poly_div_val_Z_spec_uncond.
  - apply rat_poly_div_val_Z_spec_uncond.
  - apply rat_poly_square_val_Z_spec_uncond.
  - apply rat_poly_square_val_Z_spec_uncond.
  - apply rat_poly_sub_val_Z_spec_uncond.
Qed.

Lemma rat_hyperbola_param_point_val_Z_spec :
  forall ev tv onev twov,
    rat_hyperbola_param_point_guard_Z ev tv onev twov ->
    rat_hyperbola_param_point_spec_R ev tv onev twov
      (rat_hyperbola_param_point_val_Z ev tv onev twov).
Proof.
  intros ev tv onev twov Hguard.
  unfold rat_hyperbola_param_point_guard_Z in Hguard.
  destruct Hguard as (HoneZ & HtwoZ & _).
  unfold rat_poly_one_spec_Z, rat_poly_two_spec_Z,
         rat_poly_from_arrays_spec_Z in *.
  destruct HoneZ as (HoneEq & _).
  destruct HtwoZ as (HtwoEq & _).
  subst onev twov.
  unfold rat_hyperbola_param_point_spec_R,
         rat_hyperbola_param_point_shape_spec_R.
  split.
  - unfold rat_poly_one_spec_R.
    apply rat_poly_eq_spec_R_refl.
  - split.
    + unfold rat_poly_two_spec_R.
      apply rat_poly_eq_spec_R_refl.
    + unfold rat_hyperbola_point_spec_R.
      split.
      * apply rat_hyperbola_param_unit_spec_R_refl.
      * unfold rat_hyperbola_affine_point_spec_R.
        split.
        -- unfold rat_hyperbola_param_point_val_Z,
                  rat_hyperbola_affine_x_val_Z,
                  rat_hyperbola_param_out_x_val_Z,
                  rat_hyperbola_param_x_shift_val_Z,
                  rat_hyperbola_param_real_x_val_Z,
                  rat_hyperbola_param_imag_x_val_Z,
                  rat_hyperbola_param_real_alpha_val_Z,
                  rat_hyperbola_param_imag_beta_val_Z.
           simpl.
           apply rat_poly_eq_spec_R_refl.
        -- unfold rat_hyperbola_param_point_val_Z,
                  rat_hyperbola_affine_y_val_Z,
                  rat_hyperbola_param_out_y_val_Z,
                  rat_hyperbola_param_y_shift_val_Z,
                  rat_hyperbola_param_real_y_val_Z,
                  rat_hyperbola_param_imag_y_val_Z,
                  rat_hyperbola_param_real_alpha_val_Z,
                  rat_hyperbola_param_imag_beta_val_Z.
           simpl.
           apply rat_poly_eq_spec_R_refl.
Qed.
Definition rat_hyperbola_real2_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rhv_real_scale e).

Definition rat_hyperbola_imag2_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rhv_imag_scale e).

Definition rat_hyperbola_dir_x2_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rhv_dir_x e).

Definition rat_hyperbola_dir_y2_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rhv_dir_y e).

Definition rat_hyperbola_dir_xy_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rhv_dir_x e) (rhv_dir_y e).

Definition rat_hyperbola_dir_norm_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_hyperbola_dir_x2_val_Z e)
    (rat_hyperbola_dir_y2_val_Z e).

Definition rat_hyperbola_dir_norm2_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_hyperbola_dir_norm_val_Z e).

Definition rat_hyperbola_center_dot_x_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rhv_dir_x e) (rpt_x (rhv_center e)).

Definition rat_hyperbola_center_dot_y_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rhv_dir_y e) (rpt_y (rhv_center e)).

Definition rat_hyperbola_center_dot_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_hyperbola_center_dot_x_val_Z e)
    (rat_hyperbola_center_dot_y_val_Z e).

Definition rat_hyperbola_neg_center_dot_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_neg_val_Z (rat_hyperbola_center_dot_val_Z e).

Definition rat_hyperbola_center_cross_x_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rhv_dir_y e) (rpt_x (rhv_center e)).

Definition rat_hyperbola_center_cross_y_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rhv_dir_x e) (rpt_y (rhv_center e)).

Definition rat_hyperbola_center_cross_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_hyperbola_center_cross_x_val_Z e)
    (rat_hyperbola_center_cross_y_val_Z e).

Definition rat_hyperbola_raw_a_left_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z e) (rat_hyperbola_dir_x2_val_Z e).

Definition rat_hyperbola_raw_a_right_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z e) (rat_hyperbola_dir_y2_val_Z e).

Definition rat_hyperbola_raw_A_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_hyperbola_raw_a_left_val_Z e)
    (rat_hyperbola_raw_a_right_val_Z e).

Definition rat_hyperbola_raw_a_done_Z
  (ws : addr) (ev : rat_hyperbola_val) : Assertion :=
  rat_poly_store_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp1"))
    (rat_poly_mul_val_Z
      (rat_hyperbola_imag2_val_Z ev)
      (rat_hyperbola_dir_x2_val_Z ev)) **
  rat_poly_store_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp2"))
    (rat_poly_mul_val_Z
      (rat_hyperbola_real2_val_Z ev)
      (rat_hyperbola_dir_y2_val_Z ev)) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_a"))
    (rat_poly_mul_val_Z
      (rat_hyperbola_imag2_val_Z ev)
      (rat_hyperbola_dir_x2_val_Z ev))
    (rat_poly_mul_val_Z
      (rat_hyperbola_real2_val_Z ev)
      (rat_hyperbola_dir_y2_val_Z ev)).

Definition rat_hyperbola_raw_b_base_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_add_val_Z (rat_hyperbola_imag2_val_Z e) (rat_hyperbola_real2_val_Z e).

Definition rat_hyperbola_raw_b_scaled_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_raw_b_base_val_Z e) (rat_hyperbola_dir_xy_val_Z e).

Definition rat_hyperbola_raw_B_val_Z (e : rat_hyperbola_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_raw_b_scaled_val_Z e) two.

Definition rat_hyperbola_raw_c_left_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z e) (rat_hyperbola_dir_y2_val_Z e).

Definition rat_hyperbola_raw_c_right_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z e) (rat_hyperbola_dir_x2_val_Z e).

Definition rat_hyperbola_raw_C_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_hyperbola_raw_c_left_val_Z e)
    (rat_hyperbola_raw_c_right_val_Z e).

Definition rat_hyperbola_raw_d_left_seed_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z e) (rhv_dir_x e).

Definition rat_hyperbola_raw_d_left_core_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_raw_d_left_seed_val_Z e)
    (rat_hyperbola_neg_center_dot_val_Z e).

Definition rat_hyperbola_raw_d_right_seed_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z e) (rhv_dir_y e).

Definition rat_hyperbola_raw_d_right_core_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_raw_d_right_seed_val_Z e)
    (rat_hyperbola_center_cross_val_Z e).

Definition rat_hyperbola_raw_d_left_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_hyperbola_raw_d_left_core_val_Z e)
    (rat_hyperbola_raw_d_right_core_val_Z e).

Definition rat_hyperbola_raw_D_val_Z (e : rat_hyperbola_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_raw_d_left_val_Z e) two.

Definition rat_hyperbola_raw_e_left_seed_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z e) (rhv_dir_y e).

Definition rat_hyperbola_raw_e_left_core_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_raw_e_left_seed_val_Z e)
    (rat_hyperbola_neg_center_dot_val_Z e).

Definition rat_hyperbola_raw_e_right_seed_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z e) (rhv_dir_x e).

Definition rat_hyperbola_raw_e_right_core_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_raw_e_right_seed_val_Z e)
    (rat_hyperbola_center_cross_val_Z e).

Definition rat_hyperbola_raw_e_left_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_hyperbola_raw_e_left_core_val_Z e)
    (rat_hyperbola_raw_e_right_core_val_Z e).

Definition rat_hyperbola_raw_E_val_Z (e : rat_hyperbola_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rat_hyperbola_raw_e_left_val_Z e) two.

Definition rat_hyperbola_neg_center_dot2_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_hyperbola_neg_center_dot_val_Z e).

Definition rat_hyperbola_center_cross2_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_hyperbola_center_cross_val_Z e).

Definition rat_hyperbola_raw_f_left1_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_imag2_val_Z e)
    (rat_hyperbola_neg_center_dot2_val_Z e).

Definition rat_hyperbola_raw_f_left2_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_real2_val_Z e)
    (rat_hyperbola_center_cross2_val_Z e).

Definition rat_hyperbola_raw_f_left_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_hyperbola_raw_f_left1_val_Z e)
    (rat_hyperbola_raw_f_left2_val_Z e).

Definition rat_hyperbola_raw_f_scale_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_real2_val_Z e)
    (rat_hyperbola_imag2_val_Z e).

Definition rat_hyperbola_raw_f_tail_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_hyperbola_raw_f_scale_val_Z e)
    (rat_hyperbola_dir_norm2_val_Z e).

Definition rat_hyperbola_raw_F_val_Z (e : rat_hyperbola_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_hyperbola_raw_f_left_val_Z e)
    (rat_hyperbola_raw_f_tail_val_Z e).

Definition rat_hyperbola_conic_coeffs_val_Z
  (e : rat_hyperbola_val) (two : rat_poly_val) : rat_conic_val :=
  mk_rat_conic_val
    (rat_hyperbola_raw_A_val_Z e)
    (rat_hyperbola_raw_B_val_Z e two)
    (rat_hyperbola_raw_C_val_Z e)
    (rat_hyperbola_raw_D_val_Z e two)
    (rat_hyperbola_raw_E_val_Z e two)
    (rat_hyperbola_raw_F_val_Z e).

Definition rat_hyperbola_conic_coeffs_spec_R
  (e : rat_hyperbola_val) (two : rat_poly_val) (r : rat_conic_val) : Prop :=
  rat_poly_eq_spec_R (recv_A r) (rat_hyperbola_raw_A_val_Z e) /\
  rat_poly_eq_spec_R (recv_B r) (rat_hyperbola_raw_B_val_Z e two) /\
  rat_poly_eq_spec_R (recv_C r) (rat_hyperbola_raw_C_val_Z e) /\
  rat_poly_eq_spec_R (recv_D r) (rat_hyperbola_raw_D_val_Z e two) /\
  rat_poly_eq_spec_R (recv_E r) (rat_hyperbola_raw_E_val_Z e two) /\
  rat_poly_eq_spec_R (recv_F r) (rat_hyperbola_raw_F_val_Z e).

Lemma rat_hyperbola_conic_coeffs_spec_R_refl :
  forall (e : rat_hyperbola_val) (two : rat_poly_val),
    rat_hyperbola_conic_coeffs_spec_R e two
      (rat_hyperbola_conic_coeffs_val_Z e two).
Proof.
  intros.
  unfold rat_hyperbola_conic_coeffs_spec_R, rat_hyperbola_conic_coeffs_val_Z.
  repeat split; intros x; reflexivity.
Qed.

Definition rat_hyperbola_conic_coeffs_guard_Z
  (e : rat_hyperbola_val) (two : rat_poly_val) : Prop :=
  rat_poly_two_spec_Z two /\
  rat_poly_square_guard_Z (rhv_real_scale e) /\
  rat_poly_square_guard_Z (rhv_imag_scale e) /\
  rat_poly_square_guard_Z (rhv_dir_x e) /\
  rat_poly_square_guard_Z (rhv_dir_y e) /\
  rat_poly_mul_guard_Z (rhv_dir_x e) (rhv_dir_y e) /\
  rat_poly_add_guard_Z
    (rat_hyperbola_dir_x2_val_Z e)
    (rat_hyperbola_dir_y2_val_Z e) /\
  rat_poly_square_guard_Z (rat_hyperbola_dir_norm_val_Z e) /\
  rat_poly_mul_guard_Z (rhv_dir_x e) (rpt_x (rhv_center e)) /\
  rat_poly_mul_guard_Z (rhv_dir_y e) (rpt_y (rhv_center e)) /\
  rat_poly_add_guard_Z
    (rat_hyperbola_center_dot_x_val_Z e)
    (rat_hyperbola_center_dot_y_val_Z e) /\
  rat_poly_neg_guard_Z (rat_hyperbola_center_dot_val_Z e) /\
  rat_poly_mul_guard_Z (rhv_dir_y e) (rpt_x (rhv_center e)) /\
  rat_poly_mul_guard_Z (rhv_dir_x e) (rpt_y (rhv_center e)) /\
  rat_poly_sub_guard_Z
    (rat_hyperbola_center_cross_x_val_Z e)
    (rat_hyperbola_center_cross_y_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_imag2_val_Z e)
    (rat_hyperbola_dir_x2_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_real2_val_Z e)
    (rat_hyperbola_dir_y2_val_Z e) /\
  rat_poly_sub_guard_Z
    (rat_hyperbola_raw_a_left_val_Z e)
    (rat_hyperbola_raw_a_right_val_Z e) /\
  rat_poly_add_guard_Z
    (rat_hyperbola_imag2_val_Z e)
    (rat_hyperbola_real2_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_raw_b_base_val_Z e)
    (rat_hyperbola_dir_xy_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_raw_b_scaled_val_Z e) two /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_imag2_val_Z e)
    (rat_hyperbola_dir_y2_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_real2_val_Z e)
    (rat_hyperbola_dir_x2_val_Z e) /\
  rat_poly_sub_guard_Z
    (rat_hyperbola_raw_c_left_val_Z e)
    (rat_hyperbola_raw_c_right_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_imag2_val_Z e)
    (rhv_dir_x e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_raw_d_left_seed_val_Z e)
    (rat_hyperbola_neg_center_dot_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_real2_val_Z e)
    (rhv_dir_y e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_raw_d_right_seed_val_Z e)
    (rat_hyperbola_center_cross_val_Z e) /\
  rat_poly_add_guard_Z
    (rat_hyperbola_raw_d_left_core_val_Z e)
    (rat_hyperbola_raw_d_right_core_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_raw_d_left_val_Z e) two /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_imag2_val_Z e)
    (rhv_dir_y e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_raw_e_left_seed_val_Z e)
    (rat_hyperbola_neg_center_dot_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_real2_val_Z e)
    (rhv_dir_x e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_raw_e_right_seed_val_Z e)
    (rat_hyperbola_center_cross_val_Z e) /\
  rat_poly_sub_guard_Z
    (rat_hyperbola_raw_e_left_core_val_Z e)
    (rat_hyperbola_raw_e_right_core_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_raw_e_left_val_Z e) two /\
  rat_poly_square_guard_Z (rat_hyperbola_neg_center_dot_val_Z e) /\
  rat_poly_square_guard_Z (rat_hyperbola_center_cross_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_imag2_val_Z e)
    (rat_hyperbola_neg_center_dot2_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_real2_val_Z e)
    (rat_hyperbola_center_cross2_val_Z e) /\
  rat_poly_sub_guard_Z
    (rat_hyperbola_raw_f_left1_val_Z e)
    (rat_hyperbola_raw_f_left2_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_real2_val_Z e)
    (rat_hyperbola_imag2_val_Z e) /\
  rat_poly_mul_guard_Z
    (rat_hyperbola_raw_f_scale_val_Z e)
    (rat_hyperbola_dir_norm2_val_Z e) /\
  rat_poly_sub_guard_Z
    (rat_hyperbola_raw_f_left_val_Z e)
    (rat_hyperbola_raw_f_tail_val_Z e).

Definition rat_hyperbola_param_workspace_undef_Z (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "t2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_plus_t2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_minus_t2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "two_t")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "alpha")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "beta")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_alpha")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_beta")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_y")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_y")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "x_shift")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "y_shift")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_plus_t2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_minus_t2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_x")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_y")).

Definition rat_hyperbola_param_workspace_store_Z
  (ws : addr)
  (e : rat_hyperbola_val)
  (t one two : rat_poly_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "t2"))
    (rat_hyperbola_param_t2_val_Z t) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_plus_t2"))
    (rat_hyperbola_param_one_plus_t2_val_Z t one) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_minus_t2"))
    (rat_hyperbola_param_one_minus_t2_val_Z t one) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "two_t"))
    (rat_hyperbola_param_two_t_val_Z t two) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "alpha"))
    (rat_hyperbola_param_alpha_val_Z t one) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "beta"))
    (rat_hyperbola_param_beta_val_Z t one two) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_alpha"))
    (rat_hyperbola_param_real_alpha_val_Z e t one) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_beta"))
    (rat_hyperbola_param_imag_beta_val_Z e t one two) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_x"))
    (rat_hyperbola_param_real_x_val_Z e t one) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_x"))
    (rat_hyperbola_param_imag_x_val_Z e t one two) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_y"))
    (rat_hyperbola_param_real_y_val_Z e t one) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_y"))
    (rat_hyperbola_param_imag_y_val_Z e t one two) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "x_shift"))
    (rat_hyperbola_param_x_shift_val_Z e t one two) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "y_shift"))
    (rat_hyperbola_param_y_shift_val_Z e t one two) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_plus_t2"))
    one (rat_hyperbola_param_t2_val_Z t) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_minus_t2"))
    one (rat_hyperbola_param_t2_val_Z t) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift"))
    (rat_hyperbola_param_real_x_val_Z e t one)
    (rat_hyperbola_param_imag_x_val_Z e t one two) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_x"))
    (rpt_x (rhv_center e))
    (rat_hyperbola_param_x_shift_val_Z e t one two) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift"))
    (rat_hyperbola_param_real_y_val_Z e t one)
    (rat_hyperbola_param_imag_y_val_Z e t one two) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_y"))
    (rpt_y (rhv_center e))
    (rat_hyperbola_param_y_shift_val_Z e t one two).

Definition rat_hyperbola_param_point_result_Z
  (ws out e t one two : addr)
  (r : rat_point_val)
  (ev : rat_hyperbola_val)
  (tv onev twov : rat_poly_val) : Assertion :=
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "y"))
    (rpt_y (rhv_center ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "y_shift"))
    (rat_hyperbola_param_y_shift_val_Z ev tv onev twov) **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "y")) (rpt_y r) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_y"))
    (rpt_y (rhv_center ev))
    (rat_hyperbola_param_y_shift_val_Z ev tv onev twov) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "x"))
    (rpt_x (rhv_center ev)) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "real_scale"))
    (rhv_real_scale ev) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "imag_scale"))
    (rhv_imag_scale ev) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "dir_x")) (rhv_dir_x ev) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "dir_y")) (rhv_dir_y ev) **
  rat_poly_store_Z t tv **
  rat_poly_store_Z one onev **
  rat_poly_store_Z two twov **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "t2"))
    (rat_hyperbola_param_t2_val_Z tv) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_plus_t2"))
    (rat_hyperbola_param_one_plus_t2_val_Z tv onev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_minus_t2"))
    (rat_hyperbola_param_one_minus_t2_val_Z tv onev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "two_t"))
    (rat_hyperbola_param_two_t_val_Z tv twov) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "alpha"))
    (rat_hyperbola_param_alpha_val_Z tv onev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "beta"))
    (rat_hyperbola_param_beta_val_Z tv onev twov) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_alpha"))
    (rat_hyperbola_param_real_alpha_val_Z ev tv onev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_beta"))
    (rat_hyperbola_param_imag_beta_val_Z ev tv onev twov) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_x"))
    (rat_hyperbola_param_real_x_val_Z ev tv onev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_x"))
    (rat_hyperbola_param_imag_x_val_Z ev tv onev twov) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "x_shift"))
    (rat_hyperbola_param_x_shift_val_Z ev tv onev twov) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_y"))
    (rat_hyperbola_param_real_y_val_Z ev tv onev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_y"))
    (rat_hyperbola_param_imag_y_val_Z ev tv onev twov) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_plus_t2"))
    onev (rat_hyperbola_param_t2_val_Z tv) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_minus_t2"))
    onev (rat_hyperbola_param_t2_val_Z tv) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift"))
    (rat_hyperbola_param_real_x_val_Z ev tv onev)
    (rat_hyperbola_param_imag_x_val_Z ev tv onev twov) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_x"))
    (rpt_x (rhv_center ev))
    (rat_hyperbola_param_x_shift_val_Z ev tv onev twov) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift"))
    (rat_hyperbola_param_real_y_val_Z ev tv onev)
    (rat_hyperbola_param_imag_y_val_Z ev tv onev twov) **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "x")) (rpt_x r).

Definition rat_hyperbola_missed_workspace_undef_Z (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_missed_point_workspace" ->ₛ "real_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_missed_point_workspace" ->ₛ "real_y")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_missed_point_workspace" ->ₛ "op_out_x")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_missed_point_workspace" ->ₛ "op_out_y")).

Definition rat_hyperbola_missed_workspace_store_Z
  (ws : addr) (e : rat_hyperbola_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_hyperbola_missed_point_workspace" ->ₛ "real_x"))
    (rat_hyperbola_missed_real_x_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_missed_point_workspace" ->ₛ "real_y"))
    (rat_hyperbola_missed_real_y_val_Z e) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_missed_point_workspace" ->ₛ "op_out_x"))
    (rpt_x (rhv_center e))
    (rat_hyperbola_missed_real_x_val_Z e) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_missed_point_workspace" ->ₛ "op_out_y"))
    (rpt_y (rhv_center e))
    (rat_hyperbola_missed_real_y_val_Z e).

Definition rat_hyperbola_conic_workspace_undef_Z (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_y")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp1")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp3")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp4")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left1")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_scale")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_tail")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_center_cross")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_a")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_raw_b_base")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_c")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_d_right_two")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_e")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_f_left")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_raw_f")).

Definition rat_hyperbola_conic_workspace_store_Z
  (ws : addr) (e : rat_hyperbola_val) (two : rat_poly_val) : Assertion :=
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2"))
    (rat_hyperbola_real2_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2"))
    (rat_hyperbola_imag2_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2"))
    (rat_hyperbola_dir_x2_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2"))
    (rat_hyperbola_dir_y2_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy"))
    (rat_hyperbola_dir_xy_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm"))
    (rat_hyperbola_dir_norm_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2"))
    (rat_hyperbola_dir_norm2_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x"))
    (rat_hyperbola_center_dot_x_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y"))
    (rat_hyperbola_center_dot_y_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot"))
    (rat_hyperbola_center_dot_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot"))
    (rat_hyperbola_neg_center_dot_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_x"))
    (rat_hyperbola_center_cross_x_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_y"))
    (rat_hyperbola_center_cross_y_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross"))
    (rat_hyperbola_center_cross_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot2"))
    (rat_hyperbola_neg_center_dot2_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross2"))
    (rat_hyperbola_center_cross2_val_Z e) **
  rat_hyperbola_raw_a_done_Z ws e **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp3"))
    (rat_hyperbola_raw_b_base_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp4"))
    (rat_hyperbola_raw_b_scaled_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_left"))
    (rat_hyperbola_raw_c_left_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_right"))
    (rat_hyperbola_raw_c_right_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_seed"))
    (rat_hyperbola_raw_d_left_seed_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_core"))
    (rat_hyperbola_raw_d_left_core_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left"))
    (rat_hyperbola_raw_d_left_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_seed"))
    (rat_hyperbola_raw_d_right_seed_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_core"))
    (rat_hyperbola_raw_d_right_core_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_seed"))
    (rat_hyperbola_raw_e_left_seed_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_core"))
    (rat_hyperbola_raw_e_left_core_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left"))
    (rat_hyperbola_raw_e_left_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_seed"))
    (rat_hyperbola_raw_e_right_seed_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_core"))
    (rat_hyperbola_raw_e_right_core_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left1"))
    (rat_hyperbola_raw_f_left1_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left2"))
    (rat_hyperbola_raw_f_left2_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left"))
    (rat_hyperbola_raw_f_left_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_scale"))
    (rat_hyperbola_raw_f_scale_val_Z e) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_tail"))
    (rat_hyperbola_raw_f_tail_val_Z e) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm"))
    (rat_hyperbola_dir_x2_val_Z e) (rat_hyperbola_dir_y2_val_Z e) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot"))
    (rat_hyperbola_center_dot_x_val_Z e) (rat_hyperbola_center_dot_y_val_Z e) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_center_cross"))
    (rat_hyperbola_center_cross_x_val_Z e) (rat_hyperbola_center_cross_y_val_Z e) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_raw_b_base"))
    (rat_hyperbola_imag2_val_Z e) (rat_hyperbola_real2_val_Z e) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_c"))
    (rat_hyperbola_raw_c_left_val_Z e) (rat_hyperbola_raw_c_right_val_Z e) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_d_right_two"))
    (rat_hyperbola_raw_d_left_core_val_Z e)
    (rat_hyperbola_raw_d_right_core_val_Z e) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_e"))
    (rat_hyperbola_raw_e_left_core_val_Z e)
    (rat_hyperbola_raw_e_right_core_val_Z e) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_f_left"))
    (rat_hyperbola_raw_f_left1_val_Z e)
    (rat_hyperbola_raw_f_left2_val_Z e) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_raw_f"))
    (rat_hyperbola_raw_f_left_val_Z e)
    (rat_hyperbola_raw_f_tail_val_Z e).

Definition rat_hyperbola_conic_coeffs_result_Z
  (ws out e two : addr)
  (ev : rat_hyperbola_val) (twov : rat_poly_val) (rv : rat_conic_val)
  : Assertion :=
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left"))
    (rat_poly_sub_val_Z
       (rat_poly_mul_val_Z
          (rat_hyperbola_imag2_val_Z ev)
          (rat_poly_square_val_Z (rat_hyperbola_neg_center_dot_val_Z ev)))
       (rat_poly_mul_val_Z
          (rat_hyperbola_real2_val_Z ev)
          (rat_poly_square_val_Z (rat_hyperbola_center_cross_val_Z ev)))) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_tail"))
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z
          (rat_hyperbola_real2_val_Z ev)
          (rat_hyperbola_imag2_val_Z ev))
       (rat_hyperbola_dir_norm2_val_Z ev)) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "F")) (recv_F rv) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_raw_f"))
    (rat_hyperbola_raw_f_left_val_Z ev)
    (rat_hyperbola_raw_f_tail_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_scale"))
    (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rat_hyperbola_imag2_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2"))
    (rat_hyperbola_dir_norm2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2"))
    (rat_hyperbola_real2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2"))
    (rat_hyperbola_imag2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left1"))
    (rat_poly_mul_val_Z
       (rat_hyperbola_imag2_val_Z ev)
       (rat_poly_square_val_Z (rat_hyperbola_neg_center_dot_val_Z ev))) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left2"))
    (rat_poly_mul_val_Z
       (rat_hyperbola_real2_val_Z ev)
       (rat_poly_square_val_Z (rat_hyperbola_center_cross_val_Z ev))) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_f_left"))
    (rat_poly_mul_val_Z
       (rat_hyperbola_imag2_val_Z ev)
       (rat_poly_square_val_Z (rat_hyperbola_neg_center_dot_val_Z ev)))
    (rat_poly_mul_val_Z
       (rat_hyperbola_real2_val_Z ev)
       (rat_poly_square_val_Z (rat_hyperbola_center_cross_val_Z ev))) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross2"))
    (rat_poly_square_val_Z (rat_hyperbola_center_cross_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot2"))
    (rat_poly_square_val_Z (rat_hyperbola_neg_center_dot_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross"))
    (rat_hyperbola_center_cross_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot"))
    (rat_hyperbola_neg_center_dot_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left"))
    (rat_poly_sub_val_Z
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rhv_dir_y ev))
          (rat_hyperbola_neg_center_dot_val_Z ev))
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rhv_dir_x ev))
          (rat_hyperbola_center_cross_val_Z ev))) **
  rat_poly_store_Z two twov **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "E")) (recv_E rv) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_core"))
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rhv_dir_y ev))
       (rat_hyperbola_neg_center_dot_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_core"))
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rhv_dir_x ev))
       (rat_hyperbola_center_cross_val_Z ev)) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_e"))
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rhv_dir_y ev))
       (rat_hyperbola_neg_center_dot_val_Z ev))
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rhv_dir_x ev))
       (rat_hyperbola_center_cross_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_seed"))
    (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rhv_dir_x ev)) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "dir_x")) (rhv_dir_x ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_seed"))
    (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rhv_dir_y ev)) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "dir_y")) (rhv_dir_y ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left"))
    (rat_poly_add_val_Z
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rhv_dir_x ev))
          (rat_hyperbola_neg_center_dot_val_Z ev))
       (rat_poly_mul_val_Z
          (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rhv_dir_y ev))
          (rat_hyperbola_center_cross_val_Z ev))) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "D")) (recv_D rv) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_core"))
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rhv_dir_x ev))
       (rat_hyperbola_neg_center_dot_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_core"))
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rhv_dir_y ev))
       (rat_hyperbola_center_cross_val_Z ev)) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_d_right_two"))
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rhv_dir_x ev))
       (rat_hyperbola_neg_center_dot_val_Z ev))
    (rat_poly_mul_val_Z
       (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rhv_dir_y ev))
       (rat_hyperbola_center_cross_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_seed"))
    (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rhv_dir_y ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_seed"))
    (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rhv_dir_x ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_left"))
    (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rat_hyperbola_dir_y2_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_right"))
    (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rat_hyperbola_dir_x2_val_Z ev)) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "C")) (recv_C rv) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_c"))
    (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rat_hyperbola_dir_y2_val_Z ev))
    (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rat_hyperbola_dir_x2_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2"))
    (rat_hyperbola_dir_x2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2"))
    (rat_hyperbola_dir_y2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp4"))
    (rat_hyperbola_raw_b_scaled_val_Z ev) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "B")) (recv_B rv) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp3"))
    (rat_hyperbola_raw_b_base_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy"))
    (rat_hyperbola_dir_xy_val_Z ev) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_raw_b_base"))
    (rat_hyperbola_imag2_val_Z ev) (rat_hyperbola_real2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp1"))
    (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rat_hyperbola_dir_x2_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp2"))
    (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rat_hyperbola_dir_y2_val_Z ev)) **
  rat_poly_store_Z (&(out # "rat_conic" ->ₛ "A")) (recv_A rv) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_a"))
    (rat_poly_mul_val_Z (rat_hyperbola_imag2_val_Z ev) (rat_hyperbola_dir_x2_val_Z ev))
    (rat_poly_mul_val_Z (rat_hyperbola_real2_val_Z ev) (rat_hyperbola_dir_y2_val_Z ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_x"))
    (rat_hyperbola_center_cross_x_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_y"))
    (rat_hyperbola_center_cross_y_val_Z ev) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_center_cross"))
    (rat_hyperbola_center_cross_x_val_Z ev) (rat_hyperbola_center_cross_y_val_Z ev) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "y"))
    (rpt_y (rhv_center ev)) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "x"))
    (rpt_x (rhv_center ev)) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot"))
    (rat_hyperbola_center_dot_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x"))
    (rat_hyperbola_center_dot_x_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y"))
    (rat_hyperbola_center_dot_y_val_Z ev) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot"))
    (rat_hyperbola_center_dot_x_val_Z ev) (rat_hyperbola_center_dot_y_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm"))
    (rat_hyperbola_dir_norm_val_Z ev) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm"))
    (rat_hyperbola_dir_x2_val_Z ev) (rat_hyperbola_dir_y2_val_Z ev) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "imag_scale"))
    (rhv_imag_scale ev) **
  rat_poly_store_Z (&(e # "rat_hyperbola" ->ₛ "real_scale"))
    (rhv_real_scale ev).

Definition rat_hyperbola_conic_pre_raw_a_frame_Z
  (e out ws two : addr) (ev : rat_hyperbola_val) (twov : rat_poly_val) : Assertion :=
  rat_hyperbola_store_Z e ev **
  rat_poly_store_Z two twov **
  rat_conic_store_undef_Z out **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2"))
    (rat_hyperbola_real2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2"))
    (rat_hyperbola_imag2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2"))
    (rat_hyperbola_dir_x2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2"))
    (rat_hyperbola_dir_y2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy"))
    (rat_hyperbola_dir_xy_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm"))
    (rat_hyperbola_dir_norm_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2"))
    (rat_hyperbola_dir_norm2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x"))
    (rat_hyperbola_center_dot_x_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y"))
    (rat_hyperbola_center_dot_y_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot"))
    (rat_hyperbola_center_dot_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot"))
    (rat_hyperbola_neg_center_dot_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_x"))
    (rat_hyperbola_center_cross_x_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_y"))
    (rat_hyperbola_center_cross_y_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross"))
    (rat_hyperbola_center_cross_val_Z ev) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm"))
    (rat_hyperbola_dir_x2_val_Z ev) (rat_hyperbola_dir_y2_val_Z ev) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot"))
    (rat_hyperbola_center_dot_x_val_Z ev) (rat_hyperbola_center_dot_y_val_Z ev) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_center_cross"))
    (rat_hyperbola_center_cross_x_val_Z ev) (rat_hyperbola_center_cross_y_val_Z ev) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp1")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp3")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp4")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left1")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_scale")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_tail")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_a")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_raw_b_base")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_c")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_d_right_two")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_e")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_f_left")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_raw_f")).

Definition rat_hyperbola_conic_after_raw_a_frame_Z
  (e out ws two : addr) (ev : rat_hyperbola_val) (twov : rat_poly_val) : Assertion :=
  rat_hyperbola_store_Z e ev **
  rat_poly_store_Z two twov **
  rat_poly_store_Z
    (&(out # "rat_conic" ->ₛ "A"))
    (rat_poly_sub_val_Z
      (rat_poly_mul_val_Z
        (rat_hyperbola_imag2_val_Z ev)
        (rat_hyperbola_dir_x2_val_Z ev))
      (rat_poly_mul_val_Z
        (rat_hyperbola_real2_val_Z ev)
        (rat_hyperbola_dir_y2_val_Z ev))) **
  rat_poly_store_undef_Z (&(out # "rat_conic" ->ₛ "B")) **
  rat_poly_store_undef_Z (&(out # "rat_conic" ->ₛ "C")) **
  rat_poly_store_undef_Z (&(out # "rat_conic" ->ₛ "D")) **
  rat_poly_store_undef_Z (&(out # "rat_conic" ->ₛ "E")) **
  rat_poly_store_undef_Z (&(out # "rat_conic" ->ₛ "F")) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "real2"))
    (rat_hyperbola_real2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "imag2"))
    (rat_hyperbola_imag2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_x2"))
    (rat_hyperbola_dir_x2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_y2"))
    (rat_hyperbola_dir_y2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_xy"))
    (rat_hyperbola_dir_xy_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm"))
    (rat_hyperbola_dir_norm_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "dir_norm2"))
    (rat_hyperbola_dir_norm2_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_x"))
    (rat_hyperbola_center_dot_x_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot_y"))
    (rat_hyperbola_center_dot_y_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_dot"))
    (rat_hyperbola_center_dot_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot"))
    (rat_hyperbola_neg_center_dot_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_x"))
    (rat_hyperbola_center_cross_x_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross_y"))
    (rat_hyperbola_center_cross_y_val_Z ev) **
  rat_poly_store_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross"))
    (rat_hyperbola_center_cross_val_Z ev) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_dir_norm"))
    (rat_hyperbola_dir_x2_val_Z ev) (rat_hyperbola_dir_y2_val_Z ev) **
  rat_poly_add_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_center_dot"))
    (rat_hyperbola_center_dot_x_val_Z ev) (rat_hyperbola_center_dot_y_val_Z ev) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_center_cross"))
    (rat_hyperbola_center_cross_x_val_Z ev) (rat_hyperbola_center_cross_y_val_Z ev) **
  rat_poly_store_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp1"))
    (rat_poly_mul_val_Z
      (rat_hyperbola_imag2_val_Z ev)
      (rat_hyperbola_dir_x2_val_Z ev)) **
  rat_poly_store_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp2"))
    (rat_poly_mul_val_Z
      (rat_hyperbola_real2_val_Z ev)
      (rat_hyperbola_dir_y2_val_Z ev)) **
  rat_poly_sub_workspace_result_Z
    (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_a"))
    (rat_poly_mul_val_Z
      (rat_hyperbola_imag2_val_Z ev)
      (rat_hyperbola_dir_x2_val_Z ev))
    (rat_poly_mul_val_Z
      (rat_hyperbola_real2_val_Z ev)
      (rat_hyperbola_dir_y2_val_Z ev)) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "neg_center_dot2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "center_cross2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp3")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "tmp4")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_c_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_d_right_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_seed")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_e_right_core")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left1")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left2")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_scale")) **
  rat_poly_store_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "raw_f_tail")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_sub_raw_b_base")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_c")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_d_right_two")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_e")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_add_raw_f_left")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_hyperbola_conic_coeffs_workspace" ->ₛ "op_raw_f")).
