#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_POLY_DEF_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_POLY_DEF_H

#include "poly_core_def.h"

struct rat_poly {
  struct poly num;
  struct poly den;
};

struct rat_poly_binary_workspace {
  struct poly tmp1;
  struct poly tmp2;
  struct poly tmp3;
};

#endif
