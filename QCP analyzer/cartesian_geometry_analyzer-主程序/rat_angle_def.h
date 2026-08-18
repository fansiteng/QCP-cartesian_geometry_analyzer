#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_ANGLE_DEF_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_ANGLE_DEF_H

#include "rat_line_def.h"

struct rat_angle {
  struct rat_poly det;
  struct rat_poly dot;
};

struct rat_line_angle_workspace {
  struct rat_poly det_left;
  struct rat_poly det_right;
  struct rat_poly dot_left;
  struct rat_poly dot_right;
  struct rat_poly_binary_workspace det_ws;
  struct rat_poly_binary_workspace dot_ws;
};

struct rat_angle_binary_workspace {
  struct rat_poly det_left;
  struct rat_poly det_right;
  struct rat_poly dot_left;
  struct rat_poly dot_right;
  struct rat_poly_binary_workspace det_ws;
  struct rat_poly_binary_workspace dot_ws;
};

struct rat_angle_eq_workspace {
  struct rat_poly left;
  struct rat_poly right;
  struct rat_poly_binary_workspace eq_ws;
};

struct rat_line_rotate_workspace {
  struct rat_poly A_left;
  struct rat_poly A_right;
  struct rat_poly B_left;
  struct rat_poly B_right;
  struct rat_poly ax;
  struct rat_poly by;
  struct rat_poly sum;
  struct rat_poly_binary_workspace A_ws;
  struct rat_poly_binary_workspace B_ws;
  struct rat_poly_binary_workspace sum_ws;
};

#endif
