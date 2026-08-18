#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_LINE_DEF_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_LINE_DEF_H

#include "rat_poly_def.h"

struct rat_point {
  struct rat_poly x;
  struct rat_poly y;
};

struct rat_line {
  struct rat_poly A;
  struct rat_poly B;
  struct rat_poly C;
};

struct rat_line_from_points_workspace {
  struct rat_poly c_left;
  struct rat_poly c_right;
  struct rat_poly_binary_workspace A_ws;
  struct rat_poly_binary_workspace B_ws;
  struct rat_poly_binary_workspace C_ws;
};

struct rat_line_point_slope_raw_workspace {
  struct rat_poly kx;
  struct rat_poly_binary_workspace C_ws;
};

struct rat_line_point_slope_workspace {
  struct rat_poly minus_one;
  struct rat_line_point_slope_raw_workspace raw_ws;
};

struct rat_line_intersection_workspace {
  struct rat_poly det_left;
  struct rat_poly det_right;
  struct rat_poly det;
  struct rat_poly x_left;
  struct rat_poly x_right;
  struct rat_poly x_num;
  struct rat_poly y_left;
  struct rat_poly y_right;
  struct rat_poly y_num;
  struct rat_poly_binary_workspace det_ws;
  struct rat_poly_binary_workspace x_ws;
  struct rat_poly_binary_workspace y_ws;
};

struct rat_point_distance2_workspace {
  struct rat_poly dx;
  struct rat_poly dy;
  struct rat_poly dx2;
  struct rat_poly dy2;
  struct rat_poly_binary_workspace dx_ws;
  struct rat_poly_binary_workspace dy_ws;
  struct rat_poly_binary_workspace sum_ws;
};

struct rat_point_line_distance2_workspace {
  struct rat_poly ax;
  struct rat_poly by;
  struct rat_poly eval_sum;
  struct rat_poly eval;
  struct rat_poly eval2;
  struct rat_poly A2;
  struct rat_poly B2;
  struct rat_poly norm2;
  struct rat_poly_binary_workspace eval_sum_ws;
  struct rat_poly_binary_workspace eval_ws;
  struct rat_poly_binary_workspace norm_ws;
};

struct rat_parallel_line_distance2_workspace {
  struct rat_poly c1a2;
  struct rat_poly c2a1;
  struct rat_poly u;
  struct rat_poly c1b2;
  struct rat_poly c2b1;
  struct rat_poly v;
  struct rat_poly u2;
  struct rat_poly v2;
  struct rat_poly numerator;
  struct rat_poly A1_2;
  struct rat_poly B1_2;
  struct rat_poly norm1;
  struct rat_poly A2_2;
  struct rat_poly B2_2;
  struct rat_poly norm2;
  struct rat_poly denominator;
  struct rat_poly_binary_workspace u_ws;
  struct rat_poly_binary_workspace v_ws;
  struct rat_poly_binary_workspace numerator_ws;
  struct rat_poly_binary_workspace norm1_ws;
  struct rat_poly_binary_workspace norm2_ws;
};

struct rat_lines_parallel_workspace {
  struct rat_poly left;
  struct rat_poly right;
  struct rat_poly_binary_workspace eq_ws;
};

struct rat_lines_perpendicular_workspace {
  struct rat_poly left;
  struct rat_poly right;
  struct rat_poly sum;
  struct rat_poly_binary_workspace sum_ws;
};

struct rat_line_through_point_parallel_workspace {
  struct rat_poly ax;
  struct rat_poly by;
  struct rat_poly sum;
  struct rat_poly C;
  struct rat_poly_binary_workspace sum_ws;
};

struct rat_line_through_point_perpendicular_workspace {
  struct rat_poly negA;
  struct rat_poly Ay;
  struct rat_poly Bx;
  struct rat_poly C;
  struct rat_poly_binary_workspace C_ws;
};

#endif
