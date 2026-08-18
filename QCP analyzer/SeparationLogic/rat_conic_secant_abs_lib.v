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
Require Export SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_parabola_abs_lib.

Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.

Definition rat_conic_secant_dx_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_x given) (rpt_x curve).

Definition rat_conic_secant_dy_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_y given) (rpt_y curve).

Definition rat_conic_secant_dx2_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_conic_secant_dx_val_Z curve given).

Definition rat_conic_secant_dy2_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_conic_secant_dy_val_Z curve given).

Definition rat_conic_secant_dxdy_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_conic_secant_dx_val_Z curve given)
    (rat_conic_secant_dy_val_Z curve given).

Definition rat_conic_secant_quad_A_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (recv_A conic) (rat_conic_secant_dx2_val_Z curve given).

Definition rat_conic_secant_quad_B_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (recv_B conic) (rat_conic_secant_dxdy_val_Z curve given).

Definition rat_conic_secant_quad_C_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (recv_C conic) (rat_conic_secant_dy2_val_Z curve given).

Definition rat_conic_secant_quad_sum_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_conic_secant_quad_A_val_Z conic curve given)
    (rat_conic_secant_quad_B_val_Z conic curve given).

Definition rat_conic_secant_quad_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_conic_secant_quad_sum_val_Z conic curve given)
    (rat_conic_secant_quad_C_val_Z conic curve given).

Definition rat_conic_secant_x0_dx_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpt_x curve) (rat_conic_secant_dx_val_Z curve given).

Definition rat_conic_secant_y0_dy_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpt_y curve) (rat_conic_secant_dy_val_Z curve given).

Definition rat_conic_secant_x0_dy_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpt_x curve) (rat_conic_secant_dy_val_Z curve given).

Definition rat_conic_secant_y0_dx_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpt_y curve) (rat_conic_secant_dx_val_Z curve given).

Definition rat_conic_secant_xy_cross_val_Z (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_conic_secant_x0_dy_val_Z curve given)
    (rat_conic_secant_y0_dx_val_Z curve given).

Definition rat_conic_secant_linear_A_raw_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (recv_A conic) (rat_conic_secant_x0_dx_val_Z curve given).

Definition rat_conic_secant_linear_A_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z two (rat_conic_secant_linear_A_raw_val_Z conic curve given).

Definition rat_conic_secant_linear_B_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (recv_B conic) (rat_conic_secant_xy_cross_val_Z curve given).

Definition rat_conic_secant_linear_C_raw_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (recv_C conic) (rat_conic_secant_y0_dy_val_Z curve given).

Definition rat_conic_secant_linear_C_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z two (rat_conic_secant_linear_C_raw_val_Z conic curve given).

Definition rat_conic_secant_linear_D_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (recv_D conic) (rat_conic_secant_dx_val_Z curve given).

Definition rat_conic_secant_linear_E_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (recv_E conic) (rat_conic_secant_dy_val_Z curve given).

Definition rat_conic_secant_linear_sum1_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_conic_secant_linear_A_val_Z conic curve given two)
    (rat_conic_secant_linear_B_val_Z conic curve given).

Definition rat_conic_secant_linear_sum2_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_conic_secant_linear_sum1_val_Z conic curve given two)
    (rat_conic_secant_linear_C_val_Z conic curve given two).

Definition rat_conic_secant_linear_sum3_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_conic_secant_linear_sum2_val_Z conic curve given two)
    (rat_conic_secant_linear_D_val_Z conic curve given).

Definition rat_conic_secant_linear_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_conic_secant_linear_sum3_val_Z conic curve given two)
    (rat_conic_secant_linear_E_val_Z conic curve given).

Definition rat_conic_secant_neg_linear_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_neg_val_Z (rat_conic_secant_linear_val_Z conic curve given two).

Definition rat_conic_secant_scale_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_div_val_Z
    (rat_conic_secant_neg_linear_val_Z conic curve given two)
    (rat_conic_secant_quad_val_Z conic curve given).

Definition rat_conic_secant_scale_dx_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_conic_secant_scale_val_Z conic curve given two)
    (rat_conic_secant_dx_val_Z curve given).

Definition rat_conic_secant_scale_dy_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_conic_secant_scale_val_Z conic curve given two)
    (rat_conic_secant_dy_val_Z curve given).

Definition rat_conic_secant_out_x_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rpt_x curve)
    (rat_conic_secant_scale_dx_val_Z conic curve given two).

Definition rat_conic_secant_out_y_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rpt_y curve)
    (rat_conic_secant_scale_dy_val_Z conic curve given two).

Definition rat_conic_secant_second_point_val_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : rat_point_val :=
  mk_rat_point_val
    (rat_conic_secant_out_x_val_Z conic curve given two)
    (rat_conic_secant_out_y_val_Z conic curve given two).

Definition rat_conic_secant_second_point_spec_R
  (conic : rat_conic_val) (curve given : rat_point_val)
  (two : rat_poly_val) (r : rat_point_val) : Prop :=
  rat_poly_eq_spec_R
    (rpt_x r)
    (rat_conic_secant_out_x_val_Z conic curve given two) /\
  rat_poly_eq_spec_R
    (rpt_y r)
    (rat_conic_secant_out_y_val_Z conic curve given two).

Lemma rat_conic_secant_second_point_spec_R_refl :
  forall conic curve given two,
    rat_conic_secant_second_point_spec_R conic curve given two
      (rat_conic_secant_second_point_val_Z conic curve given two).
Proof.
  intros.
  unfold rat_conic_secant_second_point_spec_R,
         rat_conic_secant_second_point_val_Z.
  simpl.
  split; unfold rat_poly_eq_spec_R; intros; reflexivity.
Qed.

Definition rat_conic_secant_second_point_guard_Z
  (conic : rat_conic_val) (curve given : rat_point_val) (two : rat_poly_val) : Prop :=
  rat_poly_sub_guard_Z (rpt_x given) (rpt_x curve) /\
  rat_poly_sub_guard_Z (rpt_y given) (rpt_y curve) /\
  rat_poly_square_guard_Z (rat_conic_secant_dx_val_Z curve given) /\
  rat_poly_square_guard_Z (rat_conic_secant_dy_val_Z curve given) /\
  rat_poly_mul_guard_Z (rat_conic_secant_dx_val_Z curve given) (rat_conic_secant_dy_val_Z curve given) /\
  rat_poly_mul_guard_Z (recv_A conic) (rat_conic_secant_dx2_val_Z curve given) /\
  rat_poly_mul_guard_Z (recv_B conic) (rat_conic_secant_dxdy_val_Z curve given) /\
  rat_poly_mul_guard_Z (recv_C conic) (rat_conic_secant_dy2_val_Z curve given) /\
  rat_poly_add_guard_Z
    (rat_conic_secant_quad_A_val_Z conic curve given)
    (rat_conic_secant_quad_B_val_Z conic curve given) /\
  rat_poly_add_guard_Z
    (rat_conic_secant_quad_sum_val_Z conic curve given)
    (rat_conic_secant_quad_C_val_Z conic curve given) /\
  rat_poly_mul_guard_Z (rpt_x curve) (rat_conic_secant_dx_val_Z curve given) /\
  rat_poly_mul_guard_Z (rpt_y curve) (rat_conic_secant_dy_val_Z curve given) /\
  rat_poly_mul_guard_Z (rpt_x curve) (rat_conic_secant_dy_val_Z curve given) /\
  rat_poly_mul_guard_Z (rpt_y curve) (rat_conic_secant_dx_val_Z curve given) /\
  rat_poly_add_guard_Z
    (rat_conic_secant_x0_dy_val_Z curve given)
    (rat_conic_secant_y0_dx_val_Z curve given) /\
  rat_poly_mul_guard_Z (recv_A conic) (rat_conic_secant_x0_dx_val_Z curve given) /\
  rat_poly_mul_guard_Z two (rat_conic_secant_linear_A_raw_val_Z conic curve given) /\
  rat_poly_mul_guard_Z (recv_B conic) (rat_conic_secant_xy_cross_val_Z curve given) /\
  rat_poly_mul_guard_Z (recv_C conic) (rat_conic_secant_y0_dy_val_Z curve given) /\
  rat_poly_mul_guard_Z two (rat_conic_secant_linear_C_raw_val_Z conic curve given) /\
  rat_poly_mul_guard_Z (recv_D conic) (rat_conic_secant_dx_val_Z curve given) /\
  rat_poly_mul_guard_Z (recv_E conic) (rat_conic_secant_dy_val_Z curve given) /\
  rat_poly_add_guard_Z
    (rat_conic_secant_linear_A_val_Z conic curve given two)
    (rat_conic_secant_linear_B_val_Z conic curve given) /\
  rat_poly_add_guard_Z
    (rat_conic_secant_linear_sum1_val_Z conic curve given two)
    (rat_conic_secant_linear_C_val_Z conic curve given two) /\
  rat_poly_add_guard_Z
    (rat_conic_secant_linear_sum2_val_Z conic curve given two)
    (rat_conic_secant_linear_D_val_Z conic curve given) /\
  rat_poly_add_guard_Z
    (rat_conic_secant_linear_sum3_val_Z conic curve given two)
    (rat_conic_secant_linear_E_val_Z conic curve given) /\
  rat_poly_neg_guard_Z (rat_conic_secant_linear_val_Z conic curve given two) /\
  rat_poly_div_guard_Z
    (rat_conic_secant_neg_linear_val_Z conic curve given two)
    (rat_conic_secant_quad_val_Z conic curve given) /\
  rat_poly_mul_guard_Z
    (rat_conic_secant_scale_val_Z conic curve given two)
    (rat_conic_secant_dx_val_Z curve given) /\
  rat_poly_mul_guard_Z
    (rat_conic_secant_scale_val_Z conic curve given two)
    (rat_conic_secant_dy_val_Z curve given) /\
  rat_poly_add_guard_Z
    (rpt_x curve)
    (rat_conic_secant_scale_dx_val_Z conic curve given two) /\
  rat_poly_add_guard_Z
    (rpt_y curve)
    (rat_conic_secant_scale_dy_val_Z conic curve given two).

Definition rat_conic_secant_workspace_undef_Z (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dx")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dy")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dx2")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dy2")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dxdy")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad_A")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad_B")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad_C")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad_sum")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "x0_dx")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "y0_dy")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "x0_dy")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "y0_dx")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "xy_cross")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_A_raw")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_A")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_B")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_C_raw")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_C")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_D")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_E")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_sum1")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_sum2")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_sum3")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "neg_linear")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "scale")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "scale_dx")) **
  rat_poly_store_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "scale_dy")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_dx")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_dy")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_quad_sum")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_quad")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_xy_cross")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_linear_sum1")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_linear_sum2")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_linear_sum3")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_linear")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_out_x")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_out_y")).

Definition rat_conic_secant_second_point_result_Z
  (ws out conic curve given two : addr)
  (cv : rat_conic_val) (curvev givenv : rat_point_val)
  (twov : rat_poly_val) (rv : rat_point_val) : Assertion :=
  rat_poly_store_Z (&(curve # "rat_point" ->ₛ "y")) (rpt_y curvev) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "scale_dy"))
    (rat_conic_secant_scale_dy_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "y")) (rpt_y rv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_out_y"))
    (rpt_y curvev) (rat_conic_secant_scale_dy_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(curve # "rat_point" ->ₛ "x")) (rpt_x curvev) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "scale_dx"))
    (rat_conic_secant_scale_dx_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "x")) (rpt_x rv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_out_x"))
    (rpt_x curvev) (rat_conic_secant_scale_dx_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "scale"))
    (rat_conic_secant_scale_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dy"))
    (rat_conic_secant_dy_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dx"))
    (rat_conic_secant_dx_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "neg_linear"))
    (rat_conic_secant_neg_linear_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad"))
    (rat_conic_secant_quad_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear"))
    (rat_conic_secant_linear_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_sum3"))
    (rat_conic_secant_linear_sum3_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_E"))
    (rat_conic_secant_linear_E_val_Z cv curvev givenv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_linear"))
    (rat_conic_secant_linear_sum3_val_Z cv curvev givenv twov)
    (rat_conic_secant_linear_E_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_sum2"))
    (rat_conic_secant_linear_sum2_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_D"))
    (rat_conic_secant_linear_D_val_Z cv curvev givenv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_linear_sum3"))
    (rat_conic_secant_linear_sum2_val_Z cv curvev givenv twov)
    (rat_conic_secant_linear_D_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_sum1"))
    (rat_conic_secant_linear_sum1_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_C"))
    (rat_conic_secant_linear_C_val_Z cv curvev givenv twov) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_linear_sum2"))
    (rat_conic_secant_linear_sum1_val_Z cv curvev givenv twov)
    (rat_conic_secant_linear_C_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_A"))
    (rat_conic_secant_linear_A_val_Z cv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_B"))
    (rat_conic_secant_linear_B_val_Z cv curvev givenv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_linear_sum1"))
    (rat_conic_secant_linear_A_val_Z cv curvev givenv twov)
    (rat_conic_secant_linear_B_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(conic # "rat_conic" ->ₛ "E")) (recv_E cv) **
  rat_poly_store_Z (&(conic # "rat_conic" ->ₛ "D")) (recv_D cv) **
  rat_poly_store_Z two twov **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_C_raw"))
    (rat_conic_secant_linear_C_raw_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(conic # "rat_conic" ->ₛ "C")) (recv_C cv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "y0_dy"))
    (rat_conic_secant_y0_dy_val_Z curvev givenv) **
  rat_poly_store_Z (&(conic # "rat_conic" ->ₛ "B")) (recv_B cv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "xy_cross"))
    (rat_conic_secant_xy_cross_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "linear_A_raw"))
    (rat_conic_secant_linear_A_raw_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(conic # "rat_conic" ->ₛ "A")) (recv_A cv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "x0_dx"))
    (rat_conic_secant_x0_dx_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "x0_dy"))
    (rat_conic_secant_x0_dy_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "y0_dx"))
    (rat_conic_secant_y0_dx_val_Z curvev givenv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_xy_cross"))
    (rat_conic_secant_x0_dy_val_Z curvev givenv)
    (rat_conic_secant_y0_dx_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad_sum"))
    (rat_conic_secant_quad_sum_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad_C"))
    (rat_conic_secant_quad_C_val_Z cv curvev givenv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_quad"))
    (rat_conic_secant_quad_sum_val_Z cv curvev givenv)
    (rat_conic_secant_quad_C_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad_A"))
    (rat_conic_secant_quad_A_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "quad_B"))
    (rat_conic_secant_quad_B_val_Z cv curvev givenv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_quad_sum"))
    (rat_conic_secant_quad_A_val_Z cv curvev givenv)
    (rat_conic_secant_quad_B_val_Z cv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dy2"))
    (rat_conic_secant_dy2_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dxdy"))
    (rat_conic_secant_dxdy_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "dx2"))
    (rat_conic_secant_dx2_val_Z curvev givenv) **
  rat_poly_store_Z (&(conic # "rat_conic" ->ₛ "F")) (recv_F cv) **
  rat_poly_store_Z (&(given # "rat_point" ->ₛ "y")) (rpt_y givenv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_dy"))
    (rpt_y givenv) (rpt_y curvev) **
  rat_poly_store_Z (&(given # "rat_point" ->ₛ "x")) (rpt_x givenv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_conic_secant_workspace" ->ₛ "op_dx"))
    (rpt_x givenv) (rpt_x curvev).

Definition rat_parabola_secant_line_dx_val_Z
  (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_x given) (rpt_x curve).

Definition rat_parabola_secant_line_dy_val_Z
  (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_y given) (rpt_y curve).

Definition rat_parabola_secant_rel_x_val_Z
  (p : rat_parabola_val) (curve : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_x curve) (rpt_x (rpv_vertex p)).

Definition rat_parabola_secant_rel_y_val_Z
  (p : rat_parabola_val) (curve : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z (rpt_y curve) (rpt_y (rpv_vertex p)).

Definition rat_parabola_secant_dir_x2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rpv_dir_x p).

Definition rat_parabola_secant_dir_y2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rpv_dir_y p).

Definition rat_parabola_secant_dir_norm_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_parabola_secant_dir_x2_val_Z p)
    (rat_parabola_secant_dir_y2_val_Z p).

Definition rat_parabola_secant_dir_norm2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_parabola_secant_dir_norm_val_Z p).

Definition rat_parabola_secant_axial_dir_norm_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_axial_scale p) (rat_parabola_secant_dir_norm_val_Z p).

Definition rat_parabola_secant_lateral2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_square_val_Z (rpv_lateral_scale p).

Definition rat_parabola_secant_lateral_norm2_val_Z (p : rat_parabola_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_parabola_secant_lateral2_val_Z p)
    (rat_parabola_secant_dir_norm2_val_Z p).

Definition rat_parabola_secant_l20_left_val_Z
  (p : rat_parabola_val) (curve : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_x p) (rat_parabola_secant_rel_y_val_Z p curve).

Definition rat_parabola_secant_l20_right_val_Z
  (p : rat_parabola_val) (curve : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_y p) (rat_parabola_secant_rel_x_val_Z p curve).

Definition rat_parabola_secant_l20_val_Z
  (p : rat_parabola_val) (curve : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_parabola_secant_l20_left_val_Z p curve)
    (rat_parabola_secant_l20_right_val_Z p curve).

Definition rat_parabola_secant_l1d_left_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_x p) (rat_parabola_secant_line_dx_val_Z curve given).

Definition rat_parabola_secant_l1d_right_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_y p) (rat_parabola_secant_line_dy_val_Z curve given).

Definition rat_parabola_secant_l1d_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_add_val_Z
    (rat_parabola_secant_l1d_left_val_Z p curve given)
    (rat_parabola_secant_l1d_right_val_Z p curve given).

Definition rat_parabola_secant_l2d_left_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_x p) (rat_parabola_secant_line_dy_val_Z curve given).

Definition rat_parabola_secant_l2d_right_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z (rpv_dir_y p) (rat_parabola_secant_line_dx_val_Z curve given).

Definition rat_parabola_secant_l2d_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_parabola_secant_l2d_left_val_Z p curve given)
    (rat_parabola_secant_l2d_right_val_Z p curve given).

Definition rat_parabola_secant_l2d2_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_square_val_Z (rat_parabola_secant_l2d_val_Z p curve given).

Definition rat_parabola_secant_quad_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_parabola_secant_axial_dir_norm_val_Z p)
    (rat_parabola_secant_l2d2_val_Z p curve given).

Definition rat_parabola_secant_linear_axial_pre_val_Z
  (p : rat_parabola_val) (curve : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_parabola_secant_axial_dir_norm_val_Z p)
    (rat_parabola_secant_l20_val_Z p curve).

Definition rat_parabola_secant_linear_axial_raw_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_parabola_secant_linear_axial_pre_val_Z p curve)
    (rat_parabola_secant_l2d_val_Z p curve given).

Definition rat_parabola_secant_linear_axial_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : rat_poly_val :=
  rat_poly_mul_val_Z two (rat_parabola_secant_linear_axial_raw_val_Z p curve given).

Definition rat_parabola_secant_linear_lateral_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_parabola_secant_lateral_norm2_val_Z p)
    (rat_parabola_secant_l1d_val_Z p curve given).

Definition rat_parabola_secant_linear_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : rat_poly_val :=
  rat_poly_sub_val_Z
    (rat_parabola_secant_linear_axial_val_Z p curve given two)
    (rat_parabola_secant_linear_lateral_val_Z p curve given).

Definition rat_parabola_secant_neg_linear_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : rat_poly_val :=
  rat_poly_neg_val_Z (rat_parabola_secant_linear_val_Z p curve given two).

Definition rat_parabola_secant_scale_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : rat_poly_val :=
  rat_poly_div_val_Z
    (rat_parabola_secant_neg_linear_val_Z p curve given two)
    (rat_parabola_secant_quad_val_Z p curve given).

Definition rat_parabola_secant_scale_dx_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_parabola_secant_scale_val_Z p curve given two)
    (rat_parabola_secant_line_dx_val_Z curve given).

Definition rat_parabola_secant_scale_dy_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : rat_poly_val :=
  rat_poly_mul_val_Z
    (rat_parabola_secant_scale_val_Z p curve given two)
    (rat_parabola_secant_line_dy_val_Z curve given).

Definition rat_parabola_secant_out_x_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : rat_poly_val :=
  rat_poly_add_val_Z
    (rpt_x curve)
    (rat_parabola_secant_scale_dx_val_Z p curve given two).

Definition rat_parabola_secant_out_y_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : rat_poly_val :=
  rat_poly_add_val_Z
    (rpt_y curve)
    (rat_parabola_secant_scale_dy_val_Z p curve given two).

Definition rat_parabola_secant_second_point_val_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : rat_point_val :=
  mk_rat_point_val
    (rat_parabola_secant_out_x_val_Z p curve given two)
    (rat_parabola_secant_out_y_val_Z p curve given two).

Definition rat_parabola_secant_second_point_spec_R
  (p : rat_parabola_val) (curve given : rat_point_val)
  (two : rat_poly_val) (r : rat_point_val) : Prop :=
  rat_poly_eq_spec_R
    (rpt_x r)
    (rat_parabola_secant_out_x_val_Z p curve given two) /\
  rat_poly_eq_spec_R
    (rpt_y r)
    (rat_parabola_secant_out_y_val_Z p curve given two).

Lemma rat_parabola_secant_second_point_spec_R_refl :
  forall p curve given two,
    rat_parabola_secant_second_point_spec_R p curve given two
      (rat_parabola_secant_second_point_val_Z p curve given two).
Proof.
  intros.
  unfold rat_parabola_secant_second_point_spec_R,
         rat_parabola_secant_second_point_val_Z.
  simpl.
  split; unfold rat_poly_eq_spec_R; intros; reflexivity.
Qed.

Definition rat_parabola_secant_second_point_guard_Z
  (p : rat_parabola_val) (curve given : rat_point_val) (two : rat_poly_val)
  : Prop :=
  rat_poly_sub_guard_Z (rpt_x given) (rpt_x curve) /\
  rat_poly_sub_guard_Z (rpt_y given) (rpt_y curve) /\
  rat_poly_sub_guard_Z (rpt_x curve) (rpt_x (rpv_vertex p)) /\
  rat_poly_sub_guard_Z (rpt_y curve) (rpt_y (rpv_vertex p)) /\
  rat_poly_square_guard_Z (rpv_dir_x p) /\
  rat_poly_square_guard_Z (rpv_dir_y p) /\
  rat_poly_add_guard_Z
    (rat_parabola_secant_dir_x2_val_Z p)
    (rat_parabola_secant_dir_y2_val_Z p) /\
  rat_poly_square_guard_Z (rat_parabola_secant_dir_norm_val_Z p) /\
  rat_poly_mul_guard_Z
    (rpv_axial_scale p)
    (rat_parabola_secant_dir_norm_val_Z p) /\
  rat_poly_square_guard_Z (rpv_lateral_scale p) /\
  rat_poly_mul_guard_Z
    (rat_parabola_secant_lateral2_val_Z p)
    (rat_parabola_secant_dir_norm2_val_Z p) /\
  rat_poly_mul_guard_Z
    (rpv_dir_x p)
    (rat_parabola_secant_rel_y_val_Z p curve) /\
  rat_poly_mul_guard_Z
    (rpv_dir_y p)
    (rat_parabola_secant_rel_x_val_Z p curve) /\
  rat_poly_sub_guard_Z
    (rat_parabola_secant_l20_left_val_Z p curve)
    (rat_parabola_secant_l20_right_val_Z p curve) /\
  rat_poly_mul_guard_Z
    (rpv_dir_x p)
    (rat_parabola_secant_line_dx_val_Z curve given) /\
  rat_poly_mul_guard_Z
    (rpv_dir_y p)
    (rat_parabola_secant_line_dy_val_Z curve given) /\
  rat_poly_add_guard_Z
    (rat_parabola_secant_l1d_left_val_Z p curve given)
    (rat_parabola_secant_l1d_right_val_Z p curve given) /\
  rat_poly_mul_guard_Z
    (rpv_dir_x p)
    (rat_parabola_secant_line_dy_val_Z curve given) /\
  rat_poly_mul_guard_Z
    (rpv_dir_y p)
    (rat_parabola_secant_line_dx_val_Z curve given) /\
  rat_poly_sub_guard_Z
    (rat_parabola_secant_l2d_left_val_Z p curve given)
    (rat_parabola_secant_l2d_right_val_Z p curve given) /\
  rat_poly_square_guard_Z
    (rat_parabola_secant_l2d_val_Z p curve given) /\
  rat_poly_mul_guard_Z
    (rat_parabola_secant_axial_dir_norm_val_Z p)
    (rat_parabola_secant_l2d2_val_Z p curve given) /\
  rat_poly_mul_guard_Z
    (rat_parabola_secant_axial_dir_norm_val_Z p)
    (rat_parabola_secant_l20_val_Z p curve) /\
  rat_poly_mul_guard_Z
    (rat_parabola_secant_linear_axial_pre_val_Z p curve)
    (rat_parabola_secant_l2d_val_Z p curve given) /\
  rat_poly_mul_guard_Z
    two
    (rat_parabola_secant_linear_axial_raw_val_Z p curve given) /\
  rat_poly_mul_guard_Z
    (rat_parabola_secant_lateral_norm2_val_Z p)
    (rat_parabola_secant_l1d_val_Z p curve given) /\
  rat_poly_sub_guard_Z
    (rat_parabola_secant_linear_axial_val_Z p curve given two)
    (rat_parabola_secant_linear_lateral_val_Z p curve given) /\
  rat_poly_neg_guard_Z
    (rat_parabola_secant_linear_val_Z p curve given two) /\
  rat_poly_div_guard_Z
    (rat_parabola_secant_neg_linear_val_Z p curve given two)
    (rat_parabola_secant_quad_val_Z p curve given) /\
  rat_poly_mul_guard_Z
    (rat_parabola_secant_scale_val_Z p curve given two)
    (rat_parabola_secant_line_dx_val_Z curve given) /\
  rat_poly_mul_guard_Z
    (rat_parabola_secant_scale_val_Z p curve given two)
    (rat_parabola_secant_line_dy_val_Z curve given) /\
  rat_poly_add_guard_Z
    (rpt_x curve)
    (rat_parabola_secant_scale_dx_val_Z p curve given two) /\
  rat_poly_add_guard_Z
    (rpt_y curve)
    (rat_parabola_secant_scale_dy_val_Z p curve given two).

Definition rat_parabola_secant_workspace_undef_Z (ws : addr) : Assertion :=
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "line_dx")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "line_dy")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "rel_x")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "rel_y")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "dir_x2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "dir_y2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "dir_norm")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "dir_norm2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "axial_dir_norm")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "lateral2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "lateral_norm2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l20_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l20_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l20")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l1d_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l1d_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l1d")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l2d_left")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l2d_right")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l2d")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l2d2")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "quad")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear_axial_pre")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear_axial_raw")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear_axial")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear_lateral")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "neg_linear")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "scale")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "scale_dx")) **
  rat_poly_store_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "scale_dy")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_line_dx")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_line_dy")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_rel_x")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_rel_y")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_dir_norm")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_l20")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_l1d")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_l2d")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_linear")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_out_x")) **
  rat_poly_workspace_undef_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_out_y")).

Definition rat_parabola_secant_second_point_result_Z
  (ws out p curve given two : addr)
  (pv : rat_parabola_val) (curvev givenv : rat_point_val)
  (twov : rat_poly_val) (rv : rat_point_val) : Assertion :=
  rat_poly_store_Z (&(curve # "rat_point" ->ₛ "y")) (rpt_y curvev) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "scale_dy"))
    (rat_parabola_secant_scale_dy_val_Z pv curvev givenv twov) **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "y")) (rpt_y rv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_out_y"))
    (rpt_y curvev) (rat_parabola_secant_scale_dy_val_Z pv curvev givenv twov) **
  rat_poly_store_Z (&(curve # "rat_point" ->ₛ "x")) (rpt_x curvev) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "scale_dx"))
    (rat_parabola_secant_scale_dx_val_Z pv curvev givenv twov) **
  rat_poly_store_Z (&(out # "rat_point" ->ₛ "x")) (rpt_x rv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_out_x"))
    (rpt_x curvev) (rat_parabola_secant_scale_dx_val_Z pv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "scale"))
    (rat_parabola_secant_scale_val_Z pv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "line_dy"))
    (rat_parabola_secant_line_dy_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "line_dx"))
    (rat_parabola_secant_line_dx_val_Z curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "neg_linear"))
    (rat_parabola_secant_neg_linear_val_Z pv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "quad"))
    (rat_parabola_secant_quad_val_Z pv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear"))
    (rat_parabola_secant_linear_val_Z pv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear_axial"))
    (rat_parabola_secant_linear_axial_val_Z pv curvev givenv twov) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear_lateral"))
    (rat_parabola_secant_linear_lateral_val_Z pv curvev givenv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_linear"))
    (rat_parabola_secant_linear_axial_val_Z pv curvev givenv twov)
    (rat_parabola_secant_linear_lateral_val_Z pv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "lateral_norm2"))
    (rat_parabola_secant_lateral_norm2_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l1d"))
    (rat_parabola_secant_l1d_val_Z pv curvev givenv) **
  rat_poly_store_Z two twov **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear_axial_raw"))
    (rat_parabola_secant_linear_axial_raw_val_Z pv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "linear_axial_pre"))
    (rat_parabola_secant_linear_axial_pre_val_Z pv curvev) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l2d"))
    (rat_parabola_secant_l2d_val_Z pv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "axial_dir_norm"))
    (rat_parabola_secant_axial_dir_norm_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l20"))
    (rat_parabola_secant_l20_val_Z pv curvev) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l2d2"))
    (rat_parabola_secant_l2d2_val_Z pv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l2d_left"))
    (rat_parabola_secant_l2d_left_val_Z pv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l2d_right"))
    (rat_parabola_secant_l2d_right_val_Z pv curvev givenv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_l2d"))
    (rat_parabola_secant_l2d_left_val_Z pv curvev givenv)
    (rat_parabola_secant_l2d_right_val_Z pv curvev givenv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "dir_y")) (rpv_dir_y pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "dir_x")) (rpv_dir_x pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l1d_left"))
    (rat_parabola_secant_l1d_left_val_Z pv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l1d_right"))
    (rat_parabola_secant_l1d_right_val_Z pv curvev givenv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_l1d"))
    (rat_parabola_secant_l1d_left_val_Z pv curvev givenv)
    (rat_parabola_secant_l1d_right_val_Z pv curvev givenv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l20_left"))
    (rat_parabola_secant_l20_left_val_Z pv curvev) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "l20_right"))
    (rat_parabola_secant_l20_right_val_Z pv curvev) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_l20"))
    (rat_parabola_secant_l20_left_val_Z pv curvev)
    (rat_parabola_secant_l20_right_val_Z pv curvev) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "rel_x"))
    (rat_parabola_secant_rel_x_val_Z pv curvev) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "rel_y"))
    (rat_parabola_secant_rel_y_val_Z pv curvev) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "lateral2"))
    (rat_parabola_secant_lateral2_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "dir_norm2"))
    (rat_parabola_secant_dir_norm2_val_Z pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "lateral_scale"))
    (rpv_lateral_scale pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "axial_scale"))
    (rpv_axial_scale pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "dir_norm"))
    (rat_parabola_secant_dir_norm_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "dir_x2"))
    (rat_parabola_secant_dir_x2_val_Z pv) **
  rat_poly_store_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "dir_y2"))
    (rat_parabola_secant_dir_y2_val_Z pv) **
  rat_poly_add_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_dir_norm"))
    (rat_parabola_secant_dir_x2_val_Z pv)
    (rat_parabola_secant_dir_y2_val_Z pv) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "vertex" .ₛ "y"))
    (rpt_y (rpv_vertex pv)) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_rel_y"))
    (rpt_y curvev) (rpt_y (rpv_vertex pv)) **
  rat_poly_store_Z (&(p # "rat_parabola" ->ₛ "vertex" .ₛ "x"))
    (rpt_x (rpv_vertex pv)) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_rel_x"))
    (rpt_x curvev) (rpt_x (rpv_vertex pv)) **
  rat_poly_store_Z (&(given # "rat_point" ->ₛ "y")) (rpt_y givenv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_line_dy"))
    (rpt_y givenv) (rpt_y curvev) **
  rat_poly_store_Z (&(given # "rat_point" ->ₛ "x")) (rpt_x givenv) **
  rat_poly_sub_workspace_result_Z (&(ws # "rat_parabola_secant_workspace" ->ₛ "op_line_dx"))
    (rpt_x givenv) (rpt_x curvev).
