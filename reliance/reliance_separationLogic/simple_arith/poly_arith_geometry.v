Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lra.
Require Import Coq.Lists.List.
Require Import Coq.Reals.Reals.
Require Import String.
From AUXLib Require Import int_auto Axioms Feq Idents VMap.
Require Import SetsClass.SetsClass.
Import SetsNotation.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From AUXLib Require Import ListLib.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Export poly_arith_model.
Import ListNotations.
Local Notation length := List.length.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Definition line_slope_num_Z
  (b_num b_den a_num a_den : list Z) : list Z :=
  poly_frac_div_num_Z b_num a_den.

Definition line_slope_den_Z
  (b_num b_den a_num a_den : list Z) : list Z :=
  poly_frac_div_den_Z b_den a_num.

Definition line_slope_diff_num_Z
  (b1_num b1_den a1_num a1_den
   b2_num b2_den a2_num a2_den : list Z) : list Z :=
  poly_frac_sub_num_Z
    (line_slope_num_Z b1_num b1_den a1_num a1_den)
    (line_slope_den_Z b1_num b1_den a1_num a1_den)
    (line_slope_num_Z b2_num b2_den a2_num a2_den)
    (line_slope_den_Z b2_num b2_den a2_num a2_den).

Definition line_slope_diff_den_Z
  (b1_num b1_den a1_num a1_den
   b2_num b2_den a2_num a2_den : list Z) : list Z :=
  poly_frac_sub_den_Z
    (line_slope_den_Z b1_num b1_den a1_num a1_den)
    (line_slope_den_Z b2_num b2_den a2_num a2_den).

Definition line_slope_neq_Z
  (b1_num b1_den a1_num a1_den
   b2_num b2_den a2_num a2_den : list Z) : Prop :=
  poly_nonzero_Z
    (line_slope_diff_num_Z
       b1_num b1_den a1_num a1_den
       b2_num b2_den a2_num a2_den).

Definition line_det_num_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : list Z :=
  poly_frac_sub_num_Z
    (poly_frac_mul_num_Z a1_num b2_num)
    (poly_frac_mul_den_Z a1_den b2_den)
    (poly_frac_mul_num_Z a2_num b1_num)
    (poly_frac_mul_den_Z a2_den b1_den).

Definition line_det_den_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : list Z :=
  poly_frac_sub_den_Z
    (poly_frac_mul_den_Z a1_den b2_den)
    (poly_frac_mul_den_Z a2_den b1_den).

Definition line_dot_num_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : list Z :=
  poly_frac_add_num_Z
    (poly_frac_mul_num_Z a1_num a2_num)
    (poly_frac_mul_den_Z a1_den a2_den)
    (poly_frac_mul_num_Z b1_num b2_num)
    (poly_frac_mul_den_Z b1_den b2_den).

Definition line_dot_den_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : list Z :=
  poly_frac_add_den_Z
    (poly_frac_mul_den_Z a1_den a2_den)
    (poly_frac_mul_den_Z b1_den b2_den).

Definition line_angle_tan_num_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : list Z :=
  poly_frac_div_num_Z
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (line_dot_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_angle_tan_den_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : list Z :=
  poly_frac_div_den_Z
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (line_dot_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_x_pre_num_Z
  (b1_num b1_den c1_num c1_den
   b2_num b2_den c2_num c2_den : list Z) : list Z :=
  poly_frac_sub_num_Z
    (poly_frac_mul_num_Z b1_num c2_num)
    (poly_frac_mul_den_Z b1_den c2_den)
    (poly_frac_mul_num_Z b2_num c1_num)
    (poly_frac_mul_den_Z b2_den c1_den).

Definition line_x_pre_den_Z
  (b1_num b1_den c1_num c1_den
   b2_num b2_den c2_num c2_den : list Z) : list Z :=
  poly_frac_sub_den_Z
    (poly_frac_mul_den_Z b1_den c2_den)
    (poly_frac_mul_den_Z b2_den c1_den).

Definition line_y_pre_num_Z
  (a1_num a1_den c1_num c1_den
   a2_num a2_den c2_num c2_den : list Z) : list Z :=
  poly_frac_sub_num_Z
    (poly_frac_mul_num_Z c1_num a2_num)
    (poly_frac_mul_den_Z c1_den a2_den)
    (poly_frac_mul_num_Z c2_num a1_num)
    (poly_frac_mul_den_Z c2_den a1_den).

Definition line_y_pre_den_Z
  (a1_num a1_den c1_num c1_den
   a2_num a2_den c2_num c2_den : list Z) : list Z :=
  poly_frac_sub_den_Z
    (poly_frac_mul_den_Z c1_den a2_den)
    (poly_frac_mul_den_Z c2_den a1_den).

Definition line_intersection_x_num_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) : list Z :=
  poly_frac_div_num_Z
    (line_x_pre_num_Z
       b1_num b1_den c1_num c1_den
       b2_num b2_den c2_num c2_den)
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_intersection_x_den_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) : list Z :=
  poly_frac_div_den_Z
    (line_x_pre_den_Z
       b1_num b1_den c1_num c1_den
       b2_num b2_den c2_num c2_den)
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_intersection_y_num_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) : list Z :=
  poly_frac_div_num_Z
    (line_y_pre_num_Z
       a1_num a1_den c1_num c1_den
       a2_num a2_den c2_num c2_den)
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_intersection_y_den_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) : list Z :=
  poly_frac_div_den_Z
    (line_y_pre_den_Z
       a1_num a1_den c1_num c1_den
       a2_num a2_den c2_num c2_den)
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition rat_line_ax_num_Z
  (a_num x_num : list Z) : list Z :=
  poly_frac_mul_num_Z a_num x_num.

Definition rat_line_ax_den_Z
  (a_den x_den : list Z) : list Z :=
  poly_frac_mul_den_Z a_den x_den.

Definition rat_line_by_num_Z
  (b_num y_num : list Z) : list Z :=
  poly_frac_mul_num_Z b_num y_num.

Definition rat_line_by_den_Z
  (b_den y_den : list Z) : list Z :=
  poly_frac_mul_den_Z b_den y_den.

Definition rat_line_axby_num_Z
  (a_num a_den b_num b_den x_num x_den y_num y_den : list Z) : list Z :=
  poly_frac_add_num_Z
    (rat_line_ax_num_Z a_num x_num)
    (rat_line_ax_den_Z a_den x_den)
    (rat_line_by_num_Z b_num y_num)
    (rat_line_by_den_Z b_den y_den).

Definition rat_line_axby_den_Z
  (a_den b_den x_den y_den : list Z) : list Z :=
  poly_frac_add_den_Z
    (rat_line_ax_den_Z a_den x_den)
    (rat_line_by_den_Z b_den y_den).

Definition rat_line_lhs_num_Z
  (a_num a_den b_num b_den c_num c_den x_num x_den y_num y_den : list Z) : list Z :=
  poly_frac_add_num_Z
    (rat_line_axby_num_Z a_num a_den b_num b_den x_num x_den y_num y_den)
    (rat_line_axby_den_Z a_den b_den x_den y_den)
    c_num
    c_den.

Definition rat_line_lhs_den_Z
  (a_den b_den c_den x_den y_den : list Z) : list Z :=
  poly_frac_add_den_Z
    (rat_line_axby_den_Z a_den b_den x_den y_den)
    c_den.

Definition rat_line_point_spec_R
  (a_num a_den b_num b_den c_num c_den
   x_num x_den y_num y_den : list Z) : Prop :=
  forall t : R,
    poly_eval_R
      (rat_line_lhs_num_Z
         a_num a_den b_num b_den c_num c_den
         x_num x_den y_num y_den) t = 0%R.

Definition line_intersection_spec_R
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den
   x_num x_den y_num y_den : list Z) : Prop :=
  rat_line_point_spec_R
    a1_num a1_den b1_num b1_den c1_num c1_den
    x_num x_den y_num y_den /\
  rat_line_point_spec_R
    a2_num a2_den b2_num b2_den c2_num c2_den
    x_num x_den y_num y_den.

Definition line_angle_spec_R
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den
   det_num det_den dot_num dot_den : list Z) : Prop :=
  poly_frac_sub_spec_R
    (poly_frac_mul_num_Z a1_num b2_num)
    (poly_frac_mul_den_Z a1_den b2_den)
    (poly_frac_mul_num_Z a2_num b1_num)
    (poly_frac_mul_den_Z a2_den b1_den)
    det_num det_den /\
  poly_frac_add_spec_R
    (poly_frac_mul_num_Z a1_num a2_num)
    (poly_frac_mul_den_Z a1_den a2_den)
    (poly_frac_mul_num_Z b1_num b2_num)
    (poly_frac_mul_den_Z b1_den b2_den)
    dot_num dot_den.

Definition line_angle_tan_spec_R
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den
   tan_num tan_den : list Z) : Prop :=
  poly_frac_div_spec_R
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (line_dot_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (line_dot_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    tan_num tan_den.

Definition line_x_pre_wf_Z
  (b1_num b1_den c1_num c1_den
   b2_num b2_den c2_num c2_den : list Z) (n m : Z) : Prop :=
  Zlength
    (line_x_pre_num_Z
       b1_num b1_den c1_num c1_den
       b2_num b2_den c2_num c2_den) = 2 * n + 2 * m - 3 /\
  Zlength
    (line_x_pre_den_Z
       b1_num b1_den c1_num c1_den
       b2_num b2_den c2_num c2_den) = 4 * m - 3.

Definition line_y_pre_wf_Z
  (a1_num a1_den c1_num c1_den
   a2_num a2_den c2_num c2_den : list Z) (n m : Z) : Prop :=
  Zlength
    (line_y_pre_num_Z
       a1_num a1_den c1_num c1_den
       a2_num a2_den c2_num c2_den) = 2 * n + 2 * m - 3 /\
  Zlength
    (line_y_pre_den_Z
       a1_num a1_den c1_num c1_den
       a2_num a2_den c2_num c2_den) = 4 * m - 3.

Definition line_det_wf_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) (n m : Z) : Prop :=
  Zlength
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) = 2 * n + 2 * m - 3 /\
  Zlength
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) = 4 * m - 3.

Definition line_dot_wf_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) (n m : Z) : Prop :=
  Zlength
    (line_dot_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) = 2 * n + 2 * m - 3 /\
  Zlength
    (line_dot_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) = 4 * m - 3.

Definition line_angle_input_wf_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) (n m : Z) : Prop :=
  rat_poly_pair_wf_Z a1_num a1_den b1_num b1_den n m /\
  rat_poly_pair_wf_Z a2_num a2_den b2_num b2_den n m /\
  line_det_wf_Z
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den n m /\
  line_dot_wf_Z
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den n m.

Definition line_intersection_den_nonzero_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) : Prop :=
  poly_nonzero_Z (poly_frac_mul_den_Z b1_den c2_den) /\
  poly_nonzero_Z (poly_frac_mul_den_Z b2_den c1_den) /\
  poly_nonzero_Z (poly_frac_mul_den_Z c1_den a2_den) /\
  poly_nonzero_Z (poly_frac_mul_den_Z c2_den a1_den) /\
  poly_nonzero_Z (poly_frac_mul_den_Z a1_den b2_den) /\
  poly_nonzero_Z (poly_frac_mul_den_Z a2_den b1_den) /\
  poly_nonzero_Z
    (line_x_pre_den_Z
       b1_num b1_den c1_num c1_den
       b2_num b2_den c2_num c2_den) /\
  poly_nonzero_Z
    (line_y_pre_den_Z
       a1_num a1_den c1_num c1_den
       a2_num a2_den c2_num c2_den) /\
  poly_nonzero_Z
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) /\
  poly_nonzero_Z
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_intersection_input_wf_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z)
  (n m : Z) : Prop :=
  rat_line_wf_Z a1_num a1_den b1_num b1_den c1_num c1_den n m /\
  rat_line_wf_Z a2_num a2_den b2_num b2_den c2_num c2_den n m /\
  rat_line_normalized_spec_R a1_num a1_den b1_num b1_den /\
  rat_line_normalized_spec_R a2_num a2_den b2_num b2_den /\
  line_slope_neq_Z
    b1_num b1_den a1_num a1_den
    b2_num b2_den a2_num a2_den /\
  line_intersection_den_nonzero_Z
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den /\
  line_x_pre_wf_Z
    b1_num b1_den c1_num c1_den
    b2_num b2_den c2_num c2_den n m /\
  line_y_pre_wf_Z
    a1_num a1_den c1_num c1_den
    a2_num a2_den c2_num c2_den n m /\
  line_det_wf_Z
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den n m.

Definition line_x_pre_int_safe_Z
  (b1_num b1_den c1_num c1_den
   b2_num b2_den c2_num c2_den : list Z) : Prop :=
  poly_frac_mul_int_safe_Z b1_num b1_den c2_num c2_den /\
  poly_frac_mul_int_safe_Z b2_num b2_den c1_num c1_den /\
  poly_frac_sub_int_safe_Z
    (poly_frac_mul_num_Z b1_num c2_num)
    (poly_frac_mul_den_Z b1_den c2_den)
    (poly_frac_mul_num_Z b2_num c1_num)
    (poly_frac_mul_den_Z b2_den c1_den).

Definition line_y_pre_int_safe_Z
  (a1_num a1_den c1_num c1_den
   a2_num a2_den c2_num c2_den : list Z) : Prop :=
  poly_frac_mul_int_safe_Z c1_num c1_den a2_num a2_den /\
  poly_frac_mul_int_safe_Z c2_num c2_den a1_num a1_den /\
  poly_frac_sub_int_safe_Z
    (poly_frac_mul_num_Z c1_num a2_num)
    (poly_frac_mul_den_Z c1_den a2_den)
    (poly_frac_mul_num_Z c2_num a1_num)
    (poly_frac_mul_den_Z c2_den a1_den).

Definition line_det_int_safe_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : Prop :=
  poly_frac_mul_int_safe_Z a1_num a1_den b2_num b2_den /\
  poly_frac_mul_int_safe_Z a2_num a2_den b1_num b1_den /\
  poly_frac_sub_int_safe_Z
    (poly_frac_mul_num_Z a1_num b2_num)
    (poly_frac_mul_den_Z a1_den b2_den)
    (poly_frac_mul_num_Z a2_num b1_num)
    (poly_frac_mul_den_Z a2_den b1_den).

Definition line_dot_int_safe_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : Prop :=
  poly_frac_mul_int_safe_Z a1_num a1_den a2_num a2_den /\
  poly_frac_mul_int_safe_Z b1_num b1_den b2_num b2_den /\
  poly_frac_add_int_safe_Z
    (poly_frac_mul_num_Z a1_num a2_num)
    (poly_frac_mul_den_Z a1_den a2_den)
    (poly_frac_mul_num_Z b1_num b2_num)
    (poly_frac_mul_den_Z b1_den b2_den).

Definition line_angle_all_int_safe_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : Prop :=
  line_det_int_safe_Z
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den /\
  line_dot_int_safe_Z
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den.

Definition line_intersection_x_int_safe_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) : Prop :=
  poly_frac_div_int_safe_Z
    (line_x_pre_num_Z
       b1_num b1_den c1_num c1_den
       b2_num b2_den c2_num c2_den)
    (line_x_pre_den_Z
       b1_num b1_den c1_num c1_den
       b2_num b2_den c2_num c2_den)
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_intersection_y_int_safe_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) : Prop :=
  poly_frac_div_int_safe_Z
    (line_y_pre_num_Z
       a1_num a1_den c1_num c1_den
       a2_num a2_den c2_num c2_den)
    (line_y_pre_den_Z
       a1_num a1_den c1_num c1_den
       a2_num a2_den c2_num c2_den)
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_intersection_all_int_safe_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) : Prop :=
  line_x_pre_int_safe_Z
    b1_num b1_den c1_num c1_den
    b2_num b2_den c2_num c2_den /\
  line_y_pre_int_safe_Z
    a1_num a1_den c1_num c1_den
    a2_num a2_den c2_num c2_den /\
  line_det_int_safe_Z
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den /\
  line_intersection_x_int_safe_Z
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den /\
  line_intersection_y_int_safe_Z
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den.

Definition line_x_pre_call_ready_Z
  (b1_num b1_den c1_num c1_den
   b2_num b2_den c2_num c2_den : list Z) (n m : Z) : Prop :=
  rat_poly_pair_wf_Z
    (poly_frac_mul_num_Z b1_num c2_num)
    (poly_frac_mul_den_Z b1_den c2_den)
    (poly_frac_mul_num_Z b2_num c1_num)
    (poly_frac_mul_den_Z b2_den c1_den)
    (2 * n - 1) (2 * m - 1) /\
  line_x_pre_int_safe_Z
    b1_num b1_den c1_num c1_den
    b2_num b2_den c2_num c2_den.

Definition line_y_pre_call_ready_Z
  (a1_num a1_den c1_num c1_den
   a2_num a2_den c2_num c2_den : list Z) (n m : Z) : Prop :=
  rat_poly_pair_wf_Z
    (poly_frac_mul_num_Z c1_num a2_num)
    (poly_frac_mul_den_Z c1_den a2_den)
    (poly_frac_mul_num_Z c2_num a1_num)
    (poly_frac_mul_den_Z c2_den a1_den)
    (2 * n - 1) (2 * m - 1) /\
  line_y_pre_int_safe_Z
    a1_num a1_den c1_num c1_den
    a2_num a2_den c2_num c2_den.

Definition line_det_call_ready_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) (n m : Z) : Prop :=
  rat_poly_pair_wf_Z
    (poly_frac_mul_num_Z a1_num b2_num)
    (poly_frac_mul_den_Z a1_den b2_den)
    (poly_frac_mul_num_Z a2_num b1_num)
    (poly_frac_mul_den_Z a2_den b1_den)
    (2 * n - 1) (2 * m - 1) /\
  line_det_int_safe_Z
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den.

Definition line_dot_call_ready_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) (n m : Z) : Prop :=
  rat_poly_pair_wf_Z
    (poly_frac_mul_num_Z a1_num a2_num)
    (poly_frac_mul_den_Z a1_den a2_den)
    (poly_frac_mul_num_Z b1_num b2_num)
    (poly_frac_mul_den_Z b1_den b2_den)
    (2 * n - 1) (2 * m - 1) /\
  line_dot_int_safe_Z
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den.

Definition line_angle_coeff_in_range_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : Prop :=
  poly_coeff_in_int_range_Z
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) /\
  poly_coeff_in_int_range_Z
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) /\
  poly_coeff_in_int_range_Z
    (line_dot_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) /\
  poly_coeff_in_int_range_Z
    (line_dot_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_angle_result_ok_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den
   det_num det_den dot_num dot_den : list Z) : Prop :=
  line_angle_spec_R
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den
    det_num det_den dot_num dot_den /\
  line_angle_coeff_in_range_Z
    a1_num a1_den b1_num b1_den
    a2_num a2_den b2_num b2_den.

Definition line_parallel_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : Prop :=
  poly_zero_Z
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_perpendicular_Z
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : Prop :=
  poly_zero_Z
    (line_dot_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition line_x_div_call_ready_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) (n m : Z) : Prop :=
  rat_poly_pair_wf_Z
    (line_x_pre_num_Z
       b1_num b1_den c1_num c1_den
       b2_num b2_den c2_num c2_den)
    (line_x_pre_den_Z
       b1_num b1_den c1_num c1_den
       b2_num b2_den c2_num c2_den)
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (2 * n + 2 * m - 3) (4 * m - 3) /\
  poly_nonzero_Z
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) /\
  line_intersection_x_int_safe_Z
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den.

Definition line_y_div_call_ready_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) (n m : Z) : Prop :=
  rat_poly_pair_wf_Z
    (line_y_pre_num_Z
       a1_num a1_den c1_num c1_den
       a2_num a2_den c2_num c2_den)
    (line_y_pre_den_Z
       a1_num a1_den c1_num c1_den
       a2_num a2_den c2_num c2_den)
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (line_det_den_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den)
    (2 * n + 2 * m - 3) (4 * m - 3) /\
  poly_nonzero_Z
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den) /\
  line_intersection_y_int_safe_Z
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den.

Definition line_intersection_coeff_in_range_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den : list Z) : Prop :=
  poly_coeff_in_int_range_Z
    (line_intersection_x_num_Z
       a1_num a1_den b1_num b1_den c1_num c1_den
       a2_num a2_den b2_num b2_den c2_num c2_den) /\
  poly_coeff_in_int_range_Z
    (line_intersection_x_den_Z
       a1_num a1_den b1_num b1_den c1_num c1_den
       a2_num a2_den b2_num b2_den c2_num c2_den) /\
  poly_coeff_in_int_range_Z
    (line_intersection_y_num_Z
       a1_num a1_den b1_num b1_den c1_num c1_den
       a2_num a2_den b2_num b2_den c2_num c2_den) /\
  poly_coeff_in_int_range_Z
    (line_intersection_y_den_Z
       a1_num a1_den b1_num b1_den c1_num c1_den
       a2_num a2_den b2_num b2_den c2_num c2_den).

Definition line_intersection_result_ok_Z
  (a1_num a1_den b1_num b1_den c1_num c1_den
   a2_num a2_den b2_num b2_den c2_num c2_den
   x_num x_den y_num y_den : list Z) : Prop :=
  line_intersection_spec_R
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den
    x_num x_den y_num y_den /\
  line_intersection_coeff_in_range_Z
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den.

Lemma poly_opp_Z_Zlength :
  forall p,
    Zlength (poly_opp_Z p) = Zlength p.
Proof.
  intros p.
  unfold poly_opp_Z.
  repeat rewrite Zlength_correct.
  rewrite map_length.
  reflexivity.
Qed.

Lemma poly_frac_mul_num_Zlength :
  forall a_num b_num,
    1 <= Zlength a_num ->
    1 <= Zlength b_num ->
    Zlength (poly_frac_mul_num_Z a_num b_num) =
    Zlength a_num + Zlength b_num - 1.
Proof.
  intros a_num b_num Ha Hb.
  unfold poly_frac_mul_num_Z, poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by lia.
  rewrite poly_result_len_exact by lia.
  lia.
Qed.

Lemma poly_frac_mul_den_Zlength :
  forall a_den b_den,
    1 <= Zlength a_den ->
    1 <= Zlength b_den ->
    Zlength (poly_frac_mul_den_Z a_den b_den) =
    Zlength a_den + Zlength b_den - 1.
Proof.
  intros a_den b_den Ha Hb.
  unfold poly_frac_mul_den_Z, poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by lia.
  rewrite poly_result_len_exact by lia.
  lia.
Qed.

Lemma poly_frac_add_num_Zlength :
  forall a_num a_den b_num b_den,
    1 <= Zlength a_num ->
    1 <= Zlength a_den ->
    1 <= Zlength b_num ->
    1 <= Zlength b_den ->
    Zlength a_num = Zlength b_num ->
    Zlength a_den = Zlength b_den ->
    Zlength (poly_frac_add_num_Z a_num a_den b_num b_den) =
    Zlength a_num + Zlength a_den - 1.
Proof.
  intros a_num a_den b_num b_den Ha_num Ha_den Hb_num Hb_den Hnum Hden.
  unfold poly_frac_add_num_Z.
  rewrite poly_add_pad_Zlength.
  unfold poly_mul_Z.
  rewrite !poly_mul_prefix_Zlength by lia.
  rewrite !poly_result_len_exact by lia.
  replace (Zlength b_num + Zlength a_den - 1)
    with (Zlength a_num + Zlength a_den - 1) by lia.
  lia.
Qed.

Lemma poly_frac_add_den_Zlength :
  forall a_den b_den,
    1 <= Zlength a_den ->
    1 <= Zlength b_den ->
    Zlength (poly_frac_add_den_Z a_den b_den) =
    Zlength a_den + Zlength b_den - 1.
Proof.
  intros a_den b_den Ha Hb.
  unfold poly_frac_add_den_Z, poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by lia.
  rewrite poly_result_len_exact by lia.
  lia.
Qed.

Lemma poly_frac_sub_num_Zlength :
  forall a_num a_den b_num b_den,
    1 <= Zlength a_num ->
    1 <= Zlength a_den ->
    1 <= Zlength b_num ->
    1 <= Zlength b_den ->
    Zlength a_num = Zlength b_num ->
    Zlength a_den = Zlength b_den ->
    Zlength (poly_frac_sub_num_Z a_num a_den b_num b_den) =
    Zlength a_num + Zlength a_den - 1.
Proof.
  intros a_num a_den b_num b_den Ha_num Ha_den Hb_num Hb_den Hnum Hden.
  unfold poly_frac_sub_num_Z, poly_sub_pad_Z.
  rewrite poly_add_pad_Zlength.
  rewrite poly_opp_Z_Zlength.
  unfold poly_mul_Z.
  rewrite !poly_mul_prefix_Zlength by lia.
  rewrite !poly_result_len_exact by lia.
  replace (Zlength b_num + Zlength a_den - 1)
    with (Zlength a_num + Zlength a_den - 1) by lia.
  lia.
Qed.

Lemma poly_frac_sub_den_Zlength :
  forall a_den b_den,
    1 <= Zlength a_den ->
    1 <= Zlength b_den ->
    Zlength (poly_frac_sub_den_Z a_den b_den) =
    Zlength a_den + Zlength b_den - 1.
Proof.
  intros a_den b_den Ha Hb.
  unfold poly_frac_sub_den_Z, poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by lia.
  rewrite poly_result_len_exact by lia.
  lia.
Qed.

Lemma poly_frac_div_num_Zlength :
  forall a_num b_den,
    1 <= Zlength a_num ->
    1 <= Zlength b_den ->
    Zlength (poly_frac_div_num_Z a_num b_den) =
    Zlength a_num + Zlength b_den - 1.
Proof.
  intros a_num b_den Ha Hb.
  unfold poly_frac_div_num_Z, poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by lia.
  rewrite poly_result_len_exact by lia.
  lia.
Qed.

Lemma poly_frac_div_den_Zlength :
  forall a_den b_num,
    1 <= Zlength a_den ->
    1 <= Zlength b_num ->
    Zlength (poly_frac_div_den_Z a_den b_num) =
    Zlength a_den + Zlength b_num - 1.
Proof.
  intros a_den b_num Ha Hb.
  unfold poly_frac_div_den_Z, poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by lia.
  rewrite poly_result_len_exact by lia.
  lia.
Qed.

Lemma line_x_pre_num_Zlength :
  forall b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den n m,
    1 <= n ->
    1 <= m ->
    Zlength b1_num = n ->
    Zlength c1_num = n ->
    Zlength b2_num = n ->
    Zlength c2_num = n ->
    Zlength b1_den = m ->
    Zlength c1_den = m ->
    Zlength b2_den = m ->
    Zlength c2_den = m ->
    Zlength
      (line_x_pre_num_Z
         b1_num b1_den c1_num c1_den
         b2_num b2_den c2_num c2_den) =
    2 * n + 2 * m - 3.
Proof.
  intros.
  unfold line_x_pre_num_Z.
  rewrite poly_frac_sub_num_Zlength.
  - unfold poly_frac_mul_num_Z, poly_frac_mul_den_Z, poly_mul_Z.
    rewrite !poly_mul_prefix_Zlength by lia.
    rewrite !poly_result_len_exact by lia.
    lia.
  - rewrite poly_frac_mul_num_Zlength by lia. lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
  - rewrite poly_frac_mul_num_Zlength by lia. lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
  - rewrite !poly_frac_mul_num_Zlength by lia. lia.
  - rewrite !poly_frac_mul_den_Zlength by lia. lia.
Qed.

Lemma line_x_pre_den_Zlength :
  forall b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den m,
    1 <= m ->
    Zlength b1_den = m ->
    Zlength c1_den = m ->
    Zlength b2_den = m ->
    Zlength c2_den = m ->
    Zlength
      (line_x_pre_den_Z
         b1_num b1_den c1_num c1_den
         b2_num b2_den c2_num c2_den) =
    4 * m - 3.
Proof.
  intros.
  unfold line_x_pre_den_Z.
  rewrite poly_frac_sub_den_Zlength.
  - rewrite !poly_frac_mul_den_Zlength by lia.
    lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
Qed.

Lemma line_y_pre_num_Zlength :
  forall a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den n m,
    1 <= n ->
    1 <= m ->
    Zlength a1_num = n ->
    Zlength c1_num = n ->
    Zlength a2_num = n ->
    Zlength c2_num = n ->
    Zlength a1_den = m ->
    Zlength c1_den = m ->
    Zlength a2_den = m ->
    Zlength c2_den = m ->
    Zlength
      (line_y_pre_num_Z
         a1_num a1_den c1_num c1_den
         a2_num a2_den c2_num c2_den) =
    2 * n + 2 * m - 3.
Proof.
  intros.
  unfold line_y_pre_num_Z.
  rewrite poly_frac_sub_num_Zlength.
  - unfold poly_frac_mul_num_Z, poly_frac_mul_den_Z, poly_mul_Z.
    rewrite !poly_mul_prefix_Zlength by lia.
    rewrite !poly_result_len_exact by lia.
    lia.
  - rewrite poly_frac_mul_num_Zlength by lia. lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
  - rewrite poly_frac_mul_num_Zlength by lia. lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
  - rewrite !poly_frac_mul_num_Zlength by lia. lia.
  - rewrite !poly_frac_mul_den_Zlength by lia. lia.
Qed.

Lemma line_y_pre_den_Zlength :
  forall a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den m,
    1 <= m ->
    Zlength a1_den = m ->
    Zlength c1_den = m ->
    Zlength a2_den = m ->
    Zlength c2_den = m ->
    Zlength
      (line_y_pre_den_Z
         a1_num a1_den c1_num c1_den
         a2_num a2_den c2_num c2_den) =
    4 * m - 3.
Proof.
  intros.
  unfold line_y_pre_den_Z.
  rewrite poly_frac_sub_den_Zlength.
  - rewrite !poly_frac_mul_den_Zlength by lia.
    lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
Qed.

Lemma line_det_num_Zlength :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m,
    1 <= n ->
    1 <= m ->
    Zlength a1_num = n ->
    Zlength b1_num = n ->
    Zlength a2_num = n ->
    Zlength b2_num = n ->
    Zlength a1_den = m ->
    Zlength b1_den = m ->
    Zlength a2_den = m ->
    Zlength b2_den = m ->
    Zlength
      (line_det_num_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den) =
    2 * n + 2 * m - 3.
Proof.
  intros.
  unfold line_det_num_Z.
  rewrite poly_frac_sub_num_Zlength.
  - unfold poly_frac_mul_num_Z, poly_frac_mul_den_Z, poly_mul_Z.
    rewrite !poly_mul_prefix_Zlength by lia.
    rewrite !poly_result_len_exact by lia.
    lia.
  - rewrite poly_frac_mul_num_Zlength by lia. lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
  - rewrite poly_frac_mul_num_Zlength by lia. lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
  - rewrite !poly_frac_mul_num_Zlength by lia. lia.
  - rewrite !poly_frac_mul_den_Zlength by lia. lia.
Qed.

Lemma line_det_den_Zlength :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den m,
    1 <= m ->
    Zlength a1_den = m ->
    Zlength b1_den = m ->
    Zlength a2_den = m ->
    Zlength b2_den = m ->
    Zlength
      (line_det_den_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den) =
    4 * m - 3.
Proof.
  intros.
  unfold line_det_den_Z.
  rewrite poly_frac_sub_den_Zlength.
  - rewrite !poly_frac_mul_den_Zlength by lia.
    lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
  - rewrite poly_frac_mul_den_Zlength by lia. lia.
Qed.

Lemma line_dot_num_Zlength :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m,
    1 <= n ->
    1 <= m ->
    Zlength a1_num = n ->
    Zlength b1_num = n ->
    Zlength a2_num = n ->
    Zlength b2_num = n ->
    Zlength a1_den = m ->
    Zlength b1_den = m ->
    Zlength a2_den = m ->
    Zlength b2_den = m ->
    Zlength
      (line_dot_num_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den) =
    2 * n + 2 * m - 3.
Proof.
  intros.
  unfold line_dot_num_Z.
  assert (Haa_num :
    Zlength (poly_frac_mul_num_Z a1_num a2_num) = 2 * n - 1).
  { rewrite poly_frac_mul_num_Zlength by lia. lia. }
  assert (Haa_den :
    Zlength (poly_frac_mul_den_Z a1_den a2_den) = 2 * m - 1).
  { rewrite poly_frac_mul_den_Zlength by lia. lia. }
  assert (Hbb_num :
    Zlength (poly_frac_mul_num_Z b1_num b2_num) = 2 * n - 1).
  { rewrite poly_frac_mul_num_Zlength by lia. lia. }
  assert (Hbb_den :
    Zlength (poly_frac_mul_den_Z b1_den b2_den) = 2 * m - 1).
  { rewrite poly_frac_mul_den_Zlength by lia. lia. }
  rewrite (poly_frac_add_num_Zlength
             (poly_frac_mul_num_Z a1_num a2_num)
             (poly_frac_mul_den_Z a1_den a2_den)
             (poly_frac_mul_num_Z b1_num b2_num)
             (poly_frac_mul_den_Z b1_den b2_den)).
  - rewrite Haa_num, Haa_den. lia.
  - rewrite Haa_num. lia.
  - rewrite Haa_den. lia.
  - rewrite Hbb_num. lia.
  - rewrite Hbb_den. lia.
  - rewrite Haa_num, Hbb_num. lia.
  - rewrite Haa_den, Hbb_den. lia.
Qed.

Lemma line_dot_den_Zlength :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den m,
    1 <= m ->
    Zlength a1_den = m ->
    Zlength b1_den = m ->
    Zlength a2_den = m ->
    Zlength b2_den = m ->
    Zlength
      (line_dot_den_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den) =
    4 * m - 3.
Proof.
  intros.
  unfold line_dot_den_Z.
  assert (Haa_den :
    Zlength (poly_frac_mul_den_Z a1_den a2_den) = 2 * m - 1).
  { rewrite poly_frac_mul_den_Zlength by lia. lia. }
  assert (Hbb_den :
    Zlength (poly_frac_mul_den_Z b1_den b2_den) = 2 * m - 1).
  { rewrite poly_frac_mul_den_Zlength by lia. lia. }
  rewrite (poly_frac_add_den_Zlength
             (poly_frac_mul_den_Z a1_den a2_den)
             (poly_frac_mul_den_Z b1_den b2_den)).
  - rewrite Haa_den, Hbb_den. lia.
  - rewrite Haa_den. lia.
  - rewrite Hbb_den. lia.
Qed.

Lemma line_angle_spec_R_correct :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m,
    1 <= n ->
    1 <= m ->
    Zlength a1_num = n ->
    Zlength b1_num = n ->
    Zlength a2_num = n ->
    Zlength b2_num = n ->
    Zlength a1_den = m ->
    Zlength b1_den = m ->
    Zlength a2_den = m ->
    Zlength b2_den = m ->
    line_angle_spec_R
      a1_num a1_den b1_num b1_den
      a2_num a2_den b2_num b2_den
      (line_det_num_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den)
      (line_det_den_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den)
      (line_dot_num_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den)
      (line_dot_den_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den).
Proof.
  intros.
  split.
  - unfold line_angle_spec_R.
    apply poly_frac_sub_spec_R_intro.
    + apply poly_mul_Z_spec_R_correct.
      * rewrite !poly_frac_mul_den_Zlength by lia.
        lia.
      * rewrite !poly_frac_mul_den_Zlength by lia.
        lia.
    + apply poly_mul_Z_spec_R_correct.
      * rewrite poly_frac_mul_num_Zlength by lia.
        lia.
      * rewrite poly_frac_mul_den_Zlength by lia.
        lia.
    + apply poly_mul_Z_spec_R_correct.
      * rewrite poly_frac_mul_num_Zlength by lia.
        lia.
      * rewrite poly_frac_mul_den_Zlength by lia.
        lia.
  - unfold line_angle_spec_R.
    apply poly_frac_add_spec_R_intro.
    + apply poly_mul_Z_spec_R_correct.
      * rewrite !poly_frac_mul_den_Zlength by lia.
        lia.
      * rewrite !poly_frac_mul_den_Zlength by lia.
        lia.
    + apply poly_mul_Z_spec_R_correct.
      * rewrite poly_frac_mul_num_Zlength by lia.
        lia.
      * rewrite poly_frac_mul_den_Zlength by lia.
        lia.
    + apply poly_mul_Z_spec_R_correct.
      * rewrite poly_frac_mul_num_Zlength by lia.
        lia.
      * rewrite poly_frac_mul_den_Zlength by lia.
        lia.
Qed.

Lemma line_angle_tan_spec_R_correct :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m,
    1 <= n ->
    1 <= m ->
    Zlength a1_num = n ->
    Zlength b1_num = n ->
    Zlength a2_num = n ->
    Zlength b2_num = n ->
    Zlength a1_den = m ->
    Zlength b1_den = m ->
    Zlength a2_den = m ->
    Zlength b2_den = m ->
    line_angle_tan_spec_R
      a1_num a1_den b1_num b1_den
      a2_num a2_den b2_num b2_den
      (line_angle_tan_num_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den)
      (line_angle_tan_den_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den).
Proof.
  intros.
  unfold line_angle_tan_spec_R.
  apply poly_frac_div_spec_R_intro.
  - apply poly_mul_Z_spec_R_correct.
    + pose proof
        (line_det_num_Zlength
           a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
           n m H H0 H1 H2 H3 H4 H5 H6 H7 H8) as Hdet_num.
      rewrite Hdet_num.
      lia.
    + pose proof
        (line_dot_den_Zlength
           a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
           m H0 H5 H6 H7 H8) as Hdot_den.
      rewrite Hdot_den.
      lia.
  - apply poly_mul_Z_spec_R_correct.
    + pose proof
        (line_det_den_Zlength
           a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
           m H0 H5 H6 H7 H8) as Hdet_den.
      rewrite Hdet_den.
      lia.
    + pose proof
        (line_dot_num_Zlength
           a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
           n m H H0 H1 H2 H3 H4 H5 H6 H7 H8) as Hdot_num.
      rewrite Hdot_num.
      lia.
Qed.

Lemma line_intersection_coord_Zlength :
  forall a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den n m,
    1 <= n ->
    1 <= m ->
    Zlength a1_num = n ->
    Zlength b1_num = n ->
    Zlength c1_num = n ->
    Zlength a2_num = n ->
    Zlength b2_num = n ->
    Zlength c2_num = n ->
    Zlength a1_den = m ->
    Zlength b1_den = m ->
    Zlength c1_den = m ->
    Zlength a2_den = m ->
    Zlength b2_den = m ->
    Zlength c2_den = m ->
    Zlength
      (line_intersection_x_num_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den) =
    2 * n + 6 * m - 7 /\
    Zlength
      (line_intersection_x_den_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den) =
    2 * n + 6 * m - 7 /\
    Zlength
      (line_intersection_y_num_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den) =
    2 * n + 6 * m - 7 /\
    Zlength
      (line_intersection_y_den_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den) =
    2 * n + 6 * m - 7.
Proof.
  intros a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den n m
         Hn Hm
         Ha1_num Hb1_num Hc1_num Ha2_num Hb2_num Hc2_num
         Ha1_den Hb1_den Hc1_den Ha2_den Hb2_den Hc2_den.
  pose proof
    (line_x_pre_num_Zlength
       b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den
       n m Hn Hm Hb1_num Hc1_num Hb2_num Hc2_num Hb1_den Hc1_den Hb2_den Hc2_den)
    as Hxpre_num.
  pose proof
    (line_x_pre_den_Zlength
       b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den
       m Hm Hb1_den Hc1_den Hb2_den Hc2_den)
    as Hxpre_den.
  pose proof
    (line_y_pre_num_Zlength
       a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den
       n m Hn Hm Ha1_num Hc1_num Ha2_num Hc2_num Ha1_den Hc1_den Ha2_den Hc2_den)
    as Hypre_num.
  pose proof
    (line_y_pre_den_Zlength
       a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den
       m Hm Ha1_den Hc1_den Ha2_den Hc2_den)
    as Hypre_den.
  pose proof
    (line_det_num_Zlength
       a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
       n m Hn Hm Ha1_num Hb1_num Ha2_num Hb2_num Ha1_den Hb1_den Ha2_den Hb2_den)
    as Hdet_num.
  pose proof
    (line_det_den_Zlength
       a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
       m Hm Ha1_den Hb1_den Ha2_den Hb2_den)
    as Hdet_den.
  repeat split.
  - unfold line_intersection_x_num_Z.
    rewrite poly_frac_div_num_Zlength.
    + rewrite Hxpre_num, Hdet_den.
      lia.
    + rewrite Hxpre_num. lia.
    + rewrite Hdet_den. lia.
  - unfold line_intersection_x_den_Z.
    rewrite poly_frac_div_den_Zlength.
    + rewrite Hxpre_den, Hdet_num.
      lia.
    + rewrite Hxpre_den. lia.
    + rewrite Hdet_num. lia.
  - unfold line_intersection_y_num_Z.
    rewrite poly_frac_div_num_Zlength.
    + rewrite Hypre_num, Hdet_den.
      lia.
    + rewrite Hypre_num. lia.
    + rewrite Hdet_den. lia.
  - unfold line_intersection_y_den_Z.
    rewrite poly_frac_div_den_Zlength.
    + rewrite Hypre_den, Hdet_num.
      lia.
    + rewrite Hypre_den. lia.
    + rewrite Hdet_num. lia.
Qed.
