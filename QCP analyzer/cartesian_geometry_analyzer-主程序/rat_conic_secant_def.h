#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_CONIC_SECANT_DEF_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_CONIC_SECANT_DEF_H

#include "rat_ellipse_def.h"
#include "rat_parabola_def.h"

struct rat_conic_secant_workspace {
  struct rat_poly dx;
  struct rat_poly dy;
  struct rat_poly dx2;
  struct rat_poly dy2;
  struct rat_poly dxdy;
  struct rat_poly quad_A;
  struct rat_poly quad_B;
  struct rat_poly quad_C;
  struct rat_poly quad_sum;
  struct rat_poly quad;
  struct rat_poly x0_dx;
  struct rat_poly y0_dy;
  struct rat_poly x0_dy;
  struct rat_poly y0_dx;
  struct rat_poly xy_cross;
  struct rat_poly linear_A_raw;
  struct rat_poly linear_A;
  struct rat_poly linear_B;
  struct rat_poly linear_C_raw;
  struct rat_poly linear_C;
  struct rat_poly linear_D;
  struct rat_poly linear_E;
  struct rat_poly linear_sum1;
  struct rat_poly linear_sum2;
  struct rat_poly linear_sum3;
  struct rat_poly linear;
  struct rat_poly neg_linear;
  struct rat_poly scale;
  struct rat_poly scale_dx;
  struct rat_poly scale_dy;
  struct rat_poly_binary_workspace op_dx;
  struct rat_poly_binary_workspace op_dy;
  struct rat_poly_binary_workspace op_quad_sum;
  struct rat_poly_binary_workspace op_quad;
  struct rat_poly_binary_workspace op_xy_cross;
  struct rat_poly_binary_workspace op_linear_sum1;
  struct rat_poly_binary_workspace op_linear_sum2;
  struct rat_poly_binary_workspace op_linear_sum3;
  struct rat_poly_binary_workspace op_linear;
  struct rat_poly_binary_workspace op_out_x;
  struct rat_poly_binary_workspace op_out_y;
};

struct rat_parabola_secant_workspace {
  struct rat_poly line_dx;
  struct rat_poly line_dy;
  struct rat_poly rel_x;
  struct rat_poly rel_y;
  struct rat_poly dir_x2;
  struct rat_poly dir_y2;
  struct rat_poly dir_norm;
  struct rat_poly dir_norm2;
  struct rat_poly axial_dir_norm;
  struct rat_poly lateral2;
  struct rat_poly lateral_norm2;
  struct rat_poly l20_left;
  struct rat_poly l20_right;
  struct rat_poly l20;
  struct rat_poly l1d_left;
  struct rat_poly l1d_right;
  struct rat_poly l1d;
  struct rat_poly l2d_left;
  struct rat_poly l2d_right;
  struct rat_poly l2d;
  struct rat_poly l2d2;
  struct rat_poly quad;
  struct rat_poly linear_axial_pre;
  struct rat_poly linear_axial_raw;
  struct rat_poly linear_axial;
  struct rat_poly linear_lateral;
  struct rat_poly linear;
  struct rat_poly neg_linear;
  struct rat_poly scale;
  struct rat_poly scale_dx;
  struct rat_poly scale_dy;
  struct rat_poly_binary_workspace op_line_dx;
  struct rat_poly_binary_workspace op_line_dy;
  struct rat_poly_binary_workspace op_rel_x;
  struct rat_poly_binary_workspace op_rel_y;
  struct rat_poly_binary_workspace op_dir_norm;
  struct rat_poly_binary_workspace op_l20;
  struct rat_poly_binary_workspace op_l1d;
  struct rat_poly_binary_workspace op_l2d;
  struct rat_poly_binary_workspace op_linear;
  struct rat_poly_binary_workspace op_out_x;
  struct rat_poly_binary_workspace op_out_y;
};

#endif
