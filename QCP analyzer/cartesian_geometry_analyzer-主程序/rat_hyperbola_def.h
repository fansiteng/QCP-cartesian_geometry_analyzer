#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_HYPERBOLA_DEF_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_HYPERBOLA_DEF_H

#include "rat_line_def.h"

struct rat_hyperbola {
  struct rat_point center;
  struct rat_poly real_scale;
  struct rat_poly imag_scale;
  struct rat_poly dir_x;
  struct rat_poly dir_y;
};

struct rat_conic {
  struct rat_poly A;
  struct rat_poly B;
  struct rat_poly C;
  struct rat_poly D;
  struct rat_poly E;
  struct rat_poly F;
};

struct rat_hyperbola_param_workspace {
  struct rat_poly t2;
  struct rat_poly one_plus_t2;
  struct rat_poly one_minus_t2;
  struct rat_poly two_t;
  struct rat_poly alpha;
  struct rat_poly beta;
  struct rat_poly real_alpha;
  struct rat_poly imag_beta;
  struct rat_poly real_x;
  struct rat_poly imag_x;
  struct rat_poly real_y;
  struct rat_poly imag_y;
  struct rat_poly x_shift;
  struct rat_poly y_shift;
  struct rat_poly_binary_workspace op_one_plus_t2;
  struct rat_poly_binary_workspace op_one_minus_t2;
  struct rat_poly_binary_workspace op_x_shift;
  struct rat_poly_binary_workspace op_out_x;
  struct rat_poly_binary_workspace op_y_shift;
  struct rat_poly_binary_workspace op_out_y;
};

struct rat_hyperbola_missed_point_workspace {
  struct rat_poly real_x;
  struct rat_poly real_y;
  struct rat_poly_binary_workspace op_out_x;
  struct rat_poly_binary_workspace op_out_y;
};

struct rat_hyperbola_conic_coeffs_workspace {
  struct rat_poly real2;
  struct rat_poly imag2;
  struct rat_poly dir_x2;
  struct rat_poly dir_y2;
  struct rat_poly dir_xy;
  struct rat_poly dir_norm;
  struct rat_poly dir_norm2;
  struct rat_poly center_dot_x;
  struct rat_poly center_dot_y;
  struct rat_poly center_dot;
  struct rat_poly center_cross_x;
  struct rat_poly center_cross_y;
  struct rat_poly center_cross;
  struct rat_poly neg_center_dot;
  struct rat_poly neg_center_dot2;
  struct rat_poly center_cross2;
  struct rat_poly tmp1;
  struct rat_poly tmp2;
  struct rat_poly tmp3;
  struct rat_poly tmp4;
  struct rat_poly raw_c_left;
  struct rat_poly raw_c_right;
  struct rat_poly raw_d_left_seed;
  struct rat_poly raw_d_left_core;
  struct rat_poly raw_d_left;
  struct rat_poly raw_d_right_seed;
  struct rat_poly raw_d_right_core;
  struct rat_poly raw_e_left_seed;
  struct rat_poly raw_e_left_core;
  struct rat_poly raw_e_left;
  struct rat_poly raw_e_right_seed;
  struct rat_poly raw_e_right_core;
  struct rat_poly raw_f_left1;
  struct rat_poly raw_f_left2;
  struct rat_poly raw_f_left;
  struct rat_poly raw_f_scale;
  struct rat_poly raw_f_tail;
  struct rat_poly_binary_workspace op_add_dir_norm;
  struct rat_poly_binary_workspace op_add_center_dot;
  struct rat_poly_binary_workspace op_sub_center_cross;
  struct rat_poly_binary_workspace op_add_raw_a;
  struct rat_poly_binary_workspace op_sub_raw_b_base;
  struct rat_poly_binary_workspace op_add_raw_c;
  struct rat_poly_binary_workspace op_d_right_two;
  struct rat_poly_binary_workspace op_add_raw_e;
  struct rat_poly_binary_workspace op_add_raw_f_left;
  struct rat_poly_binary_workspace op_raw_f;
};

#endif
