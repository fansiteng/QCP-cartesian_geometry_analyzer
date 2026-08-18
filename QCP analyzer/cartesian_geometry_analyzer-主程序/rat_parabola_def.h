#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_PARABOLA_DEF_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_PARABOLA_DEF_H

#include "rat_ellipse_def.h"

struct rat_parabola {
  struct rat_point vertex;
  struct rat_poly axial_scale;
  struct rat_poly lateral_scale;
  struct rat_poly dir_x;
  struct rat_poly dir_y;
};

struct rat_parabola_param_workspace {
  struct rat_poly t2;
  struct rat_poly axial_t2;
  struct rat_poly lateral_t;
  struct rat_poly axial_x;
  struct rat_poly lateral_x;
  struct rat_poly axial_y;
  struct rat_poly lateral_y;
  struct rat_poly x_shift;
  struct rat_poly y_shift;
  struct rat_poly_binary_workspace op_x_shift;
  struct rat_poly_binary_workspace op_out_x;
  struct rat_poly_binary_workspace op_y_shift;
  struct rat_poly_binary_workspace op_out_y;
};

struct rat_parabola_conic_coeffs_workspace {
  struct rat_poly dir_x2;
  struct rat_poly dir_y2;
  struct rat_poly dir_xy;
  struct rat_poly dir_norm;
  struct rat_poly dir_norm2;
  struct rat_poly axial_dir_norm;
  struct rat_poly lateral2;
  struct rat_poly lateral_norm2;
  struct rat_poly vertex_dot_x;
  struct rat_poly vertex_dot_y;
  struct rat_poly vertex_dot;
  struct rat_poly vertex_cross_x;
  struct rat_poly vertex_cross_y;
  struct rat_poly vertex_cross;
  struct rat_poly vertex_cross2;
  struct rat_poly raw_b_base;
  struct rat_poly raw_b_twice;
  struct rat_poly raw_d_left_seed;
  struct rat_poly raw_d_left_core;
  struct rat_poly raw_d_left_twice;
  struct rat_poly raw_d_left;
  struct rat_poly raw_d_right;
  struct rat_poly raw_e_left_seed;
  struct rat_poly raw_e_left_core;
  struct rat_poly raw_e_left;
  struct rat_poly raw_e_right;
  struct rat_poly raw_f_left;
  struct rat_poly raw_f_right;
  struct rat_poly_binary_workspace op_dir_norm;
  struct rat_poly_binary_workspace op_vertex_dot;
  struct rat_poly_binary_workspace op_vertex_cross;
  struct rat_poly_binary_workspace op_raw_b;
  struct rat_poly_binary_workspace op_raw_d_left;
  struct rat_poly_binary_workspace op_raw_d;
  struct rat_poly_binary_workspace op_raw_e;
  struct rat_poly_binary_workspace op_raw_f;
};

#endif
