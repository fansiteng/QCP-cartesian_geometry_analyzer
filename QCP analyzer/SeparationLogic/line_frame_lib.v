Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
From AUXLib Require Import int_auto Axioms Feq Idents VMap ListLib.
Require Import SetsClass.SetsClass.
Import SetsNotation.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_model.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_geometry.
Require Export SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib.
Require Export SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_extra_lib.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import line_intersection_frame_lib.

Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Definition line_max_Z (a b : Z) : Z := Z.max a b.

Definition rat_line_from_points_spec_R
  (a_num a_den b_num b_den c_num c_den
   p1x_num p1x_den p1y_num p1y_den
   p2x_num p2x_den p2y_num p2y_den : list Z) : Prop :=
  rat_line_point_spec_R
    a_num a_den b_num b_den c_num c_den
    p1x_num p1x_den p1y_num p1y_den /\
  rat_line_point_spec_R
    a_num a_den b_num b_den c_num c_den
    p2x_num p2x_den p2y_num p2y_den.

Definition rat_line_parallel_spec_R
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : Prop :=
  poly_zero_Z
    (line_det_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition rat_line_perpendicular_spec_R
  (a1_num a1_den b1_num b1_den
   a2_num a2_den b2_num b2_den : list Z) : Prop :=
  poly_zero_Z
    (line_dot_num_Z
       a1_num a1_den b1_num b1_den
       a2_num a2_den b2_num b2_den).

Definition rat_line_through_point_angle_spec_R
  (base_A_num base_A_den base_B_num base_B_den
   out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den
   point_x_num point_x_den point_y_num point_y_den
   angle_det_num angle_det_den angle_dot_num angle_dot_den : list Z) : Prop :=
  rat_line_point_spec_R
    out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den
    point_x_num point_x_den point_y_num point_y_den /\
  line_angle_tan_spec_R
    base_A_num base_A_den base_B_num base_B_den
    out_A_num out_A_den out_B_num out_B_den
    (poly_frac_div_num_Z angle_det_num angle_dot_den)
    (poly_frac_div_den_Z angle_det_den angle_dot_num).

Definition rat_line_through_point_parallel_spec_R
  (base_A_num base_A_den base_B_num base_B_den
   out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den
   point_x_num point_x_den point_y_num point_y_den : list Z) : Prop :=
  rat_line_point_spec_R
    out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den
    point_x_num point_x_den point_y_num point_y_den /\
  rat_line_parallel_spec_R
    base_A_num base_A_den base_B_num base_B_den
    out_A_num out_A_den out_B_num out_B_den.

Definition rat_line_through_point_perpendicular_spec_R
  (base_A_num base_A_den base_B_num base_B_den
   out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den
   point_x_num point_x_den point_y_num point_y_den : list Z) : Prop :=
  rat_line_point_spec_R
    out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den
    point_x_num point_x_den point_y_num point_y_den /\
  rat_line_perpendicular_spec_R
    base_A_num base_A_den base_B_num base_B_den
    out_A_num out_A_den out_B_num out_B_den.

Definition poly_frac_mul_call_frame_Z
  (out a b : addr)
  (out_num out_den a_num a_den b_num b_den : addr)
  (old_out_num_deg old_out_den_deg n m : Z)
  (la_num la_den lb_num lb_den : list Z) : Assertion :=
  rat_poly_store_undef_Z
    out out_num out_den
    old_out_num_deg old_out_den_deg
    (n + n - 1) (m + m - 1) **
  rat_poly_store_Z a a_num a_den n m la_num la_den **
  rat_poly_store_Z b b_num b_den n m lb_num lb_den.

Definition line_angle_coeff_num_deg_Z (n m : Z) : Z :=
  (n + n - 1) + (m + m - 1) - 1.

Definition line_angle_coeff_den_deg_Z (_n m : Z) : Z :=
  (m + m - 1) + (m + m - 1) - 1.

Definition line_angle_c_num_deg_Z (n m : Z) : Z :=
  line_angle_coeff_num_deg_Z n m +
  line_angle_coeff_num_deg_Z n m - 1 +
  (line_angle_coeff_den_deg_Z n m +
   line_angle_coeff_den_deg_Z n m - 1) - 1.

Definition line_angle_c_den_deg_Z (n m : Z) : Z :=
  line_angle_coeff_den_deg_Z n m +
  line_angle_coeff_den_deg_Z n m - 1 +
  (line_angle_coeff_den_deg_Z n m +
   line_angle_coeff_den_deg_Z n m - 1) - 1.

Definition line_angle_dotA_num_Z ldot_num la_num :=
  poly_frac_mul_num_Z ldot_num la_num.

Definition line_angle_dotA_den_Z ldot_den la_den :=
  poly_frac_mul_den_Z ldot_den la_den.

Definition line_angle_detB_num_Z ldet_num lb_num :=
  poly_frac_mul_num_Z ldet_num lb_num.

Definition line_angle_detB_den_Z ldet_den lb_den :=
  poly_frac_mul_den_Z ldet_den lb_den.

Definition line_angle_detA_num_Z ldet_num la_num :=
  poly_frac_mul_num_Z ldet_num la_num.

Definition line_angle_detA_den_Z ldet_den la_den :=
  poly_frac_mul_den_Z ldet_den la_den.

Definition line_angle_dotB_num_Z ldot_num lb_num :=
  poly_frac_mul_num_Z ldot_num lb_num.

Definition line_angle_dotB_den_Z ldot_den lb_den :=
  poly_frac_mul_den_Z ldot_den lb_den.

Definition line_angle_positive_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den :=
  poly_frac_sub_num_Z
    (line_angle_dotA_num_Z ldot_num la_num)
    (line_angle_dotA_den_Z ldot_den la_den)
    (line_angle_detB_num_Z ldet_num lb_num)
    (line_angle_detB_den_Z ldet_den lb_den).

Definition line_angle_positive_A_den_Z ldot_den la_den ldet_den lb_den :=
  poly_frac_sub_den_Z
    (line_angle_dotA_den_Z ldot_den la_den)
    (line_angle_detB_den_Z ldet_den lb_den).

Definition line_angle_positive_B_num_Z ldet_num ldet_den la_num la_den ldot_num ldot_den lb_num lb_den :=
  poly_frac_add_num_Z
    (line_angle_detA_num_Z ldet_num la_num)
    (line_angle_detA_den_Z ldet_den la_den)
    (line_angle_dotB_num_Z ldot_num lb_num)
    (line_angle_dotB_den_Z ldot_den lb_den).

Definition line_angle_positive_B_den_Z ldet_den la_den ldot_den lb_den :=
  poly_frac_add_den_Z
    (line_angle_detA_den_Z ldet_den la_den)
    (line_angle_dotB_den_Z ldot_den lb_den).

Definition line_angle_negative_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den :=
  poly_frac_add_num_Z
    (line_angle_dotA_num_Z ldot_num la_num)
    (line_angle_dotA_den_Z ldot_den la_den)
    (line_angle_detB_num_Z ldet_num lb_num)
    (line_angle_detB_den_Z ldet_den lb_den).

Definition line_angle_negative_A_den_Z ldot_den la_den ldet_den lb_den :=
  poly_frac_add_den_Z
    (line_angle_dotA_den_Z ldot_den la_den)
    (line_angle_detB_den_Z ldet_den lb_den).

Definition line_angle_negative_B_num_Z ldot_num ldot_den lb_num lb_den ldet_num ldet_den la_num la_den :=
  poly_frac_sub_num_Z
    (line_angle_dotB_num_Z ldot_num lb_num)
    (line_angle_dotB_den_Z ldot_den lb_den)
    (line_angle_detA_num_Z ldet_num la_num)
    (line_angle_detA_den_Z ldet_den la_den).

Definition line_angle_negative_B_den_Z ldot_den lb_den ldet_den la_den :=
  poly_frac_sub_den_Z
    (line_angle_dotB_den_Z ldot_den lb_den)
    (line_angle_detA_den_Z ldet_den la_den).

Definition line_angle_ax_num_Z a_num lpx_num n m :=
  poly_frac_mul_num_Z a_num (poly_pad_Z lpx_num (line_angle_coeff_num_deg_Z n m)).

Definition line_angle_ax_den_Z a_den lpx_den n m :=
  poly_frac_mul_den_Z a_den (poly_pad_Z lpx_den (line_angle_coeff_den_deg_Z n m)).

Definition line_angle_by_num_Z b_num lpy_num n m :=
  poly_frac_mul_num_Z b_num (poly_pad_Z lpy_num (line_angle_coeff_num_deg_Z n m)).

Definition line_angle_by_den_Z b_den lpy_den n m :=
  poly_frac_mul_den_Z b_den (poly_pad_Z lpy_den (line_angle_coeff_den_deg_Z n m)).

Definition line_angle_c_pre_num_Z ax_num ax_den by_num by_den :=
  poly_frac_add_num_Z ax_num ax_den by_num by_den.

Definition line_angle_c_pre_den_Z ax_den by_den :=
  poly_frac_add_den_Z ax_den by_den.

Definition line_angle_degree_safe_Z (n m : Z) : Prop :=
  let coeff_num_deg := line_angle_coeff_num_deg_Z n m in
  let coeff_den_deg := line_angle_coeff_den_deg_Z n m in
  let c_num_deg := line_angle_c_num_deg_Z n m in
  let c_den_deg := line_angle_c_den_deg_Z n m in
  n + n - 1 <= 2147483647 /\
  -2147483648 <= n + n - 1 /\
  m + m - 1 <= 2147483647 /\
  -2147483648 <= m + m - 1 /\
  coeff_num_deg <= 2147483647 /\
  -2147483648 <= coeff_num_deg /\
  coeff_den_deg <= 2147483647 /\
  -2147483648 <= coeff_den_deg /\
  coeff_num_deg + coeff_num_deg - 1 <= 2147483647 /\
  -2147483648 <= coeff_num_deg + coeff_num_deg - 1 /\
  coeff_den_deg + coeff_den_deg - 1 <= 2147483647 /\
  -2147483648 <= coeff_den_deg + coeff_den_deg - 1 /\
  c_num_deg <= 2147483647 /\
  -2147483648 <= c_num_deg /\
  c_den_deg <= 2147483647 /\
  -2147483648 <= c_den_deg.

Definition line_through_point_angle_positive_call_ready_Z
  (la_num la_den lb_num lb_den : list Z)
  (lpx_num lpx_den lpy_num lpy_den : list Z)
  (ldet_num ldet_den ldot_num ldot_den : list Z)
  (n m : Z) : Prop :=
  line_angle_degree_safe_Z n m /\
  poly_frac_mul_call_ready_Z ldot_num ldot_den la_num la_den n m /\
  poly_frac_mul_call_ready_Z ldet_num ldet_den lb_num lb_den n m /\
  poly_frac_sub_call_ready_Z
    (line_angle_dotA_num_Z ldot_num la_num)
    (line_angle_dotA_den_Z ldot_den la_den)
    (line_angle_detB_num_Z ldet_num lb_num)
    (line_angle_detB_den_Z ldet_den lb_den)
    (n + n - 1) (m + m - 1) /\
  poly_frac_mul_call_ready_Z ldet_num ldet_den la_num la_den n m /\
  poly_frac_mul_call_ready_Z ldot_num ldot_den lb_num lb_den n m /\
  poly_frac_add_call_ready_Z
    (line_angle_detA_num_Z ldet_num la_num)
    (line_angle_detA_den_Z ldet_den la_den)
    (line_angle_dotB_num_Z ldot_num lb_num)
    (line_angle_dotB_den_Z ldot_den lb_den)
    (n + n - 1) (m + m - 1) /\
  rat_poly_pad_call_ready_Z
    lpx_num lpx_den n m
    (line_angle_coeff_num_deg_Z n m)
    (line_angle_coeff_den_deg_Z n m) /\
  rat_poly_pad_call_ready_Z
    lpy_num lpy_den n m
    (line_angle_coeff_num_deg_Z n m)
    (line_angle_coeff_den_deg_Z n m) /\
  poly_frac_mul_call_ready_Z
    (line_angle_positive_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den)
    (line_angle_positive_A_den_Z ldot_den la_den ldet_den lb_den)
    (poly_pad_Z lpx_num (line_angle_coeff_num_deg_Z n m))
    (poly_pad_Z lpx_den (line_angle_coeff_den_deg_Z n m))
    (line_angle_coeff_num_deg_Z n m)
    (line_angle_coeff_den_deg_Z n m) /\
  poly_frac_mul_call_ready_Z
    (line_angle_positive_B_num_Z ldet_num ldet_den la_num la_den ldot_num ldot_den lb_num lb_den)
    (line_angle_positive_B_den_Z ldet_den la_den ldot_den lb_den)
    (poly_pad_Z lpy_num (line_angle_coeff_num_deg_Z n m))
    (poly_pad_Z lpy_den (line_angle_coeff_den_deg_Z n m))
    (line_angle_coeff_num_deg_Z n m)
    (line_angle_coeff_den_deg_Z n m) /\
  poly_frac_add_call_ready_Z
    (line_angle_ax_num_Z
       (line_angle_positive_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den)
       lpx_num n m)
    (line_angle_ax_den_Z
       (line_angle_positive_A_den_Z ldot_den la_den ldet_den lb_den)
       lpx_den n m)
    (line_angle_by_num_Z
       (line_angle_positive_B_num_Z ldet_num ldet_den la_num la_den ldot_num ldot_den lb_num lb_den)
       lpy_num n m)
    (line_angle_by_den_Z
       (line_angle_positive_B_den_Z ldet_den la_den ldot_den lb_den)
       lpy_den n m)
    (line_angle_coeff_num_deg_Z n m + line_angle_coeff_num_deg_Z n m - 1)
    (line_angle_coeff_den_deg_Z n m + line_angle_coeff_den_deg_Z n m - 1) /\
  rat_poly_neg_call_ready_Z
    (line_angle_c_pre_num_Z
       (line_angle_ax_num_Z
          (line_angle_positive_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den)
          lpx_num n m)
       (line_angle_ax_den_Z
          (line_angle_positive_A_den_Z ldot_den la_den ldet_den lb_den)
          lpx_den n m)
       (line_angle_by_num_Z
          (line_angle_positive_B_num_Z ldet_num ldet_den la_num la_den ldot_num ldot_den lb_num lb_den)
          lpy_num n m)
       (line_angle_by_den_Z
          (line_angle_positive_B_den_Z ldet_den la_den ldot_den lb_den)
          lpy_den n m))
    (line_angle_c_pre_den_Z
       (line_angle_ax_den_Z
          (line_angle_positive_A_den_Z ldot_den la_den ldet_den lb_den)
          lpx_den n m)
       (line_angle_by_den_Z
          (line_angle_positive_B_den_Z ldet_den la_den ldot_den lb_den)
          lpy_den n m))
    (line_angle_c_num_deg_Z n m)
    (line_angle_c_den_deg_Z n m).

Definition line_through_point_angle_negative_call_ready_Z
  (la_num la_den lb_num lb_den : list Z)
  (lpx_num lpx_den lpy_num lpy_den : list Z)
  (ldet_num ldet_den ldot_num ldot_den : list Z)
  (n m : Z) : Prop :=
  line_angle_degree_safe_Z n m /\
  poly_frac_mul_call_ready_Z ldot_num ldot_den la_num la_den n m /\
  poly_frac_mul_call_ready_Z ldet_num ldet_den lb_num lb_den n m /\
  poly_frac_add_call_ready_Z
    (line_angle_dotA_num_Z ldot_num la_num)
    (line_angle_dotA_den_Z ldot_den la_den)
    (line_angle_detB_num_Z ldet_num lb_num)
    (line_angle_detB_den_Z ldet_den lb_den)
    (n + n - 1) (m + m - 1) /\
  poly_frac_mul_call_ready_Z ldet_num ldet_den la_num la_den n m /\
  poly_frac_mul_call_ready_Z ldot_num ldot_den lb_num lb_den n m /\
  poly_frac_sub_call_ready_Z
    (line_angle_dotB_num_Z ldot_num lb_num)
    (line_angle_dotB_den_Z ldot_den lb_den)
    (line_angle_detA_num_Z ldet_num la_num)
    (line_angle_detA_den_Z ldet_den la_den)
    (n + n - 1) (m + m - 1) /\
  rat_poly_pad_call_ready_Z
    lpx_num lpx_den n m
    (line_angle_coeff_num_deg_Z n m)
    (line_angle_coeff_den_deg_Z n m) /\
  rat_poly_pad_call_ready_Z
    lpy_num lpy_den n m
    (line_angle_coeff_num_deg_Z n m)
    (line_angle_coeff_den_deg_Z n m) /\
  poly_frac_mul_call_ready_Z
    (line_angle_negative_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den)
    (line_angle_negative_A_den_Z ldot_den la_den ldet_den lb_den)
    (poly_pad_Z lpx_num (line_angle_coeff_num_deg_Z n m))
    (poly_pad_Z lpx_den (line_angle_coeff_den_deg_Z n m))
    (line_angle_coeff_num_deg_Z n m)
    (line_angle_coeff_den_deg_Z n m) /\
  poly_frac_mul_call_ready_Z
    (line_angle_negative_B_num_Z ldot_num ldot_den lb_num lb_den ldet_num ldet_den la_num la_den)
    (line_angle_negative_B_den_Z ldot_den lb_den ldet_den la_den)
    (poly_pad_Z lpy_num (line_angle_coeff_num_deg_Z n m))
    (poly_pad_Z lpy_den (line_angle_coeff_den_deg_Z n m))
    (line_angle_coeff_num_deg_Z n m)
    (line_angle_coeff_den_deg_Z n m) /\
  poly_frac_add_call_ready_Z
    (line_angle_ax_num_Z
       (line_angle_negative_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den)
       lpx_num n m)
    (line_angle_ax_den_Z
       (line_angle_negative_A_den_Z ldot_den la_den ldet_den lb_den)
       lpx_den n m)
    (line_angle_by_num_Z
       (line_angle_negative_B_num_Z ldot_num ldot_den lb_num lb_den ldet_num ldet_den la_num la_den)
       lpy_num n m)
    (line_angle_by_den_Z
       (line_angle_negative_B_den_Z ldot_den lb_den ldet_den la_den)
       lpy_den n m)
    (line_angle_coeff_num_deg_Z n m + line_angle_coeff_num_deg_Z n m - 1)
    (line_angle_coeff_den_deg_Z n m + line_angle_coeff_den_deg_Z n m - 1) /\
  rat_poly_neg_call_ready_Z
    (line_angle_c_pre_num_Z
       (line_angle_ax_num_Z
          (line_angle_negative_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den)
          lpx_num n m)
       (line_angle_ax_den_Z
          (line_angle_negative_A_den_Z ldot_den la_den ldet_den lb_den)
          lpx_den n m)
       (line_angle_by_num_Z
          (line_angle_negative_B_num_Z ldot_num ldot_den lb_num lb_den ldet_num ldet_den la_num la_den)
          lpy_num n m)
       (line_angle_by_den_Z
          (line_angle_negative_B_den_Z ldot_den lb_den ldet_den la_den)
          lpy_den n m))
    (line_angle_c_pre_den_Z
       (line_angle_ax_den_Z
          (line_angle_negative_A_den_Z ldot_den la_den ldet_den lb_den)
          lpx_den n m)
       (line_angle_by_den_Z
          (line_angle_negative_B_den_Z ldot_den lb_den ldet_den la_den)
          lpy_den n m))
    (line_angle_c_num_deg_Z n m)
    (line_angle_c_den_deg_Z n m).

Definition line_angle_result_frame_Z
  (ws base point angle : addr)
  (out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den : addr)
  (dot_A_num dot_A_den det_B_num det_B_den det_A_num det_A_den dot_B_num dot_B_den : addr)
  (point_x_pad_num point_x_pad_den point_y_pad_num point_y_pad_den : addr)
  (ax_num ax_den by_num by_den ax_plus_by_num ax_plus_by_den : addr)
  (sub_tmp1 sub_tmp2 b_sub_tmp1 b_sub_tmp2 c_sub_tmp1 c_sub_tmp2 : addr)
  (base_A_num base_A_den base_B_num base_B_den base_C_num base_C_den : addr)
  (point_x_num point_x_den point_y_num point_y_den : addr)
  (angle_det_num angle_det_den angle_dot_num angle_dot_den : addr)
  (dot_before_det : bool)
  (n m : Z)
  (outA_num outA_den outB_num outB_den : list Z)
  (b_tmp1_val b_tmp2_val : list Z)
  (la_num la_den lb_num lb_den lc_num lc_den : list Z)
  (lpx_num lpx_den lpy_num lpy_den : list Z)
  (ldet_num ldet_den ldot_num ldot_den : list Z) : Assertion :=
  let coeff_num_deg := line_angle_coeff_num_deg_Z n m in
  let coeff_den_deg := line_angle_coeff_den_deg_Z n m in
  let c_num_deg := line_angle_c_num_deg_Z n m in
  let c_den_deg := line_angle_c_den_deg_Z n m in
  let dotA_num := line_angle_dotA_num_Z ldot_num la_num in
  let dotA_den := line_angle_dotA_den_Z ldot_den la_den in
  let detB_num := line_angle_detB_num_Z ldet_num lb_num in
  let detB_den := line_angle_detB_den_Z ldet_den lb_den in
  let detA_num := line_angle_detA_num_Z ldet_num la_num in
  let detA_den := line_angle_detA_den_Z ldet_den la_den in
  let dotB_num := line_angle_dotB_num_Z ldot_num lb_num in
  let dotB_den := line_angle_dotB_den_Z ldot_den lb_den in
  let ax_val_num := line_angle_ax_num_Z outA_num lpx_num n m in
  let ax_val_den := line_angle_ax_den_Z outA_den lpx_den n m in
  let by_val_num := line_angle_by_num_Z outB_num lpy_num n m in
  let by_val_den := line_angle_by_den_Z outB_den lpy_den n m in
  let c_pre_num := line_angle_c_pre_num_Z ax_val_num ax_val_den by_val_num by_val_den in
  let c_pre_den := line_angle_c_pre_den_Z ax_val_den by_val_den in
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "out" .ₛ "C"))
    out_C_num out_C_den c_num_deg c_den_deg
    (poly_neg_Z c_pre_num) c_pre_den **
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "ax_plus_by"))
    ax_plus_by_num ax_plus_by_den c_num_deg c_den_deg c_pre_num c_pre_den **
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "ax"))
    ax_num ax_den
    (coeff_num_deg + coeff_num_deg - 1)
    (coeff_den_deg + coeff_den_deg - 1)
    ax_val_num ax_val_den **
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "b_y"))
    by_num by_den
    (coeff_num_deg + coeff_num_deg - 1)
    (coeff_den_deg + coeff_den_deg - 1)
    by_val_num by_val_den **
  IntArray.full c_sub_tmp1 c_num_deg (poly_mul_Z ax_val_num by_val_den) **
  IntArray.full c_sub_tmp2 c_num_deg (poly_mul_Z by_val_num ax_val_den) **
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "out" .ₛ "B"))
    out_B_num out_B_den coeff_num_deg coeff_den_deg outB_num outB_den **
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "point_y_pad"))
    point_y_pad_num point_y_pad_den coeff_num_deg coeff_den_deg
    (poly_pad_Z lpy_num coeff_num_deg) (poly_pad_Z lpy_den coeff_den_deg) **
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "out" .ₛ "A"))
    out_A_num out_A_den coeff_num_deg coeff_den_deg outA_num outA_den **
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "point_x_pad"))
    point_x_pad_num point_x_pad_den coeff_num_deg coeff_den_deg
    (poly_pad_Z lpx_num coeff_num_deg) (poly_pad_Z lpx_den coeff_den_deg) **
  rat_poly_store_Z (&(point # "rat_point" ->ₛ "y"))
    point_y_num point_y_den n m lpy_num lpy_den **
  rat_poly_store_Z (&(point # "rat_point" ->ₛ "x"))
    point_x_num point_x_den n m lpx_num lpx_den **
  (if dot_before_det then
     rat_poly_store_Z
       (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "dot_B"))
       dot_B_num dot_B_den (n + n - 1) (m + m - 1) dotB_num dotB_den **
     rat_poly_store_Z
       (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "det_A"))
       det_A_num det_A_den (n + n - 1) (m + m - 1) detA_num detA_den
   else
     rat_poly_store_Z
       (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "det_A"))
       det_A_num det_A_den (n + n - 1) (m + m - 1) detA_num detA_den **
     rat_poly_store_Z
       (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "dot_B"))
       dot_B_num dot_B_den (n + n - 1) (m + m - 1) dotB_num dotB_den) **
  IntArray.full b_sub_tmp1 coeff_num_deg b_tmp1_val **
  IntArray.full b_sub_tmp2 coeff_num_deg b_tmp2_val **
  rat_poly_store_Z (&(angle # "rat_angle" ->ₛ "dot"))
    angle_dot_num angle_dot_den n m ldot_num ldot_den **
  rat_poly_store_Z (&(base # "rat_line" ->ₛ "B"))
    base_B_num base_B_den n m lb_num lb_den **
  rat_poly_store_Z (&(angle # "rat_angle" ->ₛ "det"))
    angle_det_num angle_det_den n m ldet_num ldet_den **
  rat_poly_store_Z (&(base # "rat_line" ->ₛ "A"))
    base_A_num base_A_den n m la_num la_den **
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "dot_A"))
    dot_A_num dot_A_den (n + n - 1) (m + m - 1) dotA_num dotA_den **
  rat_poly_store_Z
    (&(ws # "rat_line_through_point_angle_workspace" ->ₛ "det_B"))
    det_B_num det_B_den (n + n - 1) (m + m - 1) detB_num detB_den **
  IntArray.full sub_tmp1 coeff_num_deg (poly_mul_Z dotA_num detB_den) **
  IntArray.full sub_tmp2 coeff_num_deg (poly_mul_Z detB_num dotA_den) **
  &(ws # "rat_line_through_point_angle_workspace" ->ₛ "op_ws" .ₛ "sub_tmp1") # Ptr |-> sub_tmp1 **
  &(ws # "rat_line_through_point_angle_workspace" ->ₛ "op_ws" .ₛ "sub_tmp2") # Ptr |-> sub_tmp2 **
  &(ws # "rat_line_through_point_angle_workspace" ->ₛ "b_sub_tmp1") # Ptr |-> b_sub_tmp1 **
  &(ws # "rat_line_through_point_angle_workspace" ->ₛ "b_sub_tmp2") # Ptr |-> b_sub_tmp2 **
  &(ws # "rat_line_through_point_angle_workspace" ->ₛ "c_sub_tmp1") # Ptr |-> c_sub_tmp1 **
  &(ws # "rat_line_through_point_angle_workspace" ->ₛ "c_sub_tmp2") # Ptr |-> c_sub_tmp2 **
  rat_poly_store_Z (&(base # "rat_line" ->ₛ "C"))
    base_C_num base_C_den n m lc_num lc_den.

Definition line_through_point_angle_positive_result_frame_Z
  (ws base point angle : addr)
  (out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den : addr)
  (dot_A_num dot_A_den det_B_num det_B_den det_A_num det_A_den dot_B_num dot_B_den : addr)
  (point_x_pad_num point_x_pad_den point_y_pad_num point_y_pad_den : addr)
  (ax_num ax_den by_num by_den ax_plus_by_num ax_plus_by_den : addr)
  (sub_tmp1 sub_tmp2 b_sub_tmp1 b_sub_tmp2 c_sub_tmp1 c_sub_tmp2 : addr)
  (base_A_num base_A_den base_B_num base_B_den base_C_num base_C_den : addr)
  (point_x_num point_x_den point_y_num point_y_den : addr)
  (angle_det_num angle_det_den angle_dot_num angle_dot_den : addr)
  (n m : Z)
  (la_num la_den lb_num lb_den lc_num lc_den : list Z)
  (lpx_num lpx_den lpy_num lpy_den : list Z)
  (ldet_num ldet_den ldot_num ldot_den : list Z) : Assertion :=
  line_angle_result_frame_Z ws base point angle
    out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den
    dot_A_num dot_A_den det_B_num det_B_den det_A_num det_A_den dot_B_num dot_B_den
    point_x_pad_num point_x_pad_den point_y_pad_num point_y_pad_den
    ax_num ax_den by_num by_den ax_plus_by_num ax_plus_by_den
    sub_tmp1 sub_tmp2 b_sub_tmp1 b_sub_tmp2 c_sub_tmp1 c_sub_tmp2
    base_A_num base_A_den base_B_num base_B_den base_C_num base_C_den
    point_x_num point_x_den point_y_num point_y_den
    angle_det_num angle_det_den angle_dot_num angle_dot_den false n m
    (line_angle_positive_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den)
    (line_angle_positive_A_den_Z ldot_den la_den ldet_den lb_den)
    (line_angle_positive_B_num_Z ldet_num ldet_den la_num la_den ldot_num ldot_den lb_num lb_den)
    (line_angle_positive_B_den_Z ldet_den la_den ldot_den lb_den)
    (poly_mul_Z (line_angle_detA_num_Z ldet_num la_num)
                (line_angle_dotB_den_Z ldot_den lb_den))
    (poly_mul_Z (line_angle_dotB_num_Z ldot_num lb_num)
                (line_angle_detA_den_Z ldet_den la_den))
    la_num la_den lb_num lb_den lc_num lc_den
    lpx_num lpx_den lpy_num lpy_den
    ldet_num ldet_den ldot_num ldot_den.

Definition line_through_point_angle_negative_result_frame_Z
  (ws base point angle : addr)
  (out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den : addr)
  (dot_A_num dot_A_den det_B_num det_B_den det_A_num det_A_den dot_B_num dot_B_den : addr)
  (point_x_pad_num point_x_pad_den point_y_pad_num point_y_pad_den : addr)
  (ax_num ax_den by_num by_den ax_plus_by_num ax_plus_by_den : addr)
  (sub_tmp1 sub_tmp2 b_sub_tmp1 b_sub_tmp2 c_sub_tmp1 c_sub_tmp2 : addr)
  (base_A_num base_A_den base_B_num base_B_den base_C_num base_C_den : addr)
  (point_x_num point_x_den point_y_num point_y_den : addr)
  (angle_det_num angle_det_den angle_dot_num angle_dot_den : addr)
  (n m : Z)
  (la_num la_den lb_num lb_den lc_num lc_den : list Z)
  (lpx_num lpx_den lpy_num lpy_den : list Z)
  (ldet_num ldet_den ldot_num ldot_den : list Z) : Assertion :=
  line_angle_result_frame_Z ws base point angle
    out_A_num out_A_den out_B_num out_B_den out_C_num out_C_den
    dot_A_num dot_A_den det_B_num det_B_den det_A_num det_A_den dot_B_num dot_B_den
    point_x_pad_num point_x_pad_den point_y_pad_num point_y_pad_den
    ax_num ax_den by_num by_den ax_plus_by_num ax_plus_by_den
    sub_tmp1 sub_tmp2 b_sub_tmp1 b_sub_tmp2 c_sub_tmp1 c_sub_tmp2
    base_A_num base_A_den base_B_num base_B_den base_C_num base_C_den
    point_x_num point_x_den point_y_num point_y_den
    angle_det_num angle_det_den angle_dot_num angle_dot_den true n m
    (line_angle_negative_A_num_Z ldot_num ldot_den la_num la_den ldet_num ldet_den lb_num lb_den)
    (line_angle_negative_A_den_Z ldot_den la_den ldet_den lb_den)
    (line_angle_negative_B_num_Z ldot_num ldot_den lb_num lb_den ldet_num ldet_den la_num la_den)
    (line_angle_negative_B_den_Z ldot_den lb_den ldet_den la_den)
    (poly_mul_Z (line_angle_dotB_num_Z ldot_num lb_num)
                (line_angle_detA_den_Z ldet_den la_den))
    (poly_mul_Z (line_angle_detA_num_Z ldet_num la_num)
                (line_angle_dotB_den_Z ldot_den lb_den))
    la_num la_den lb_num lb_den lc_num lc_den
    lpx_num lpx_den lpy_num lpy_den
    ldet_num ldet_den ldot_num ldot_den.
