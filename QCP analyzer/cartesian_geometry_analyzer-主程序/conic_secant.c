#include "int_array_def.h"
#include "rat_geo_def.h"
#include "rat_poly_extra_iface.h"

/*
 * Given a conic
 *
 *   A*x^2 + B*x*y + C*y^2 + D*x + E*y + F = 0
 *
 * and a known point P0=(x0,y0) on it, draw the line through P0 and an
 * arbitrary given point Q=(x1,y1).  With d=Q-P0 and
 *
 *   P(s) = P0 + s*d,
 *
 * substituting into the conic gives
 *
 *   f(P(s)) = f(P0) + s*linear + s^2*quad.
 *
 * Since f(P0)=0, the other finite intersection is at
 *
 *   s = -linear / quad.
 *
 * Caller obligations:
 * - curve_point is on conic;
 * - quad is nonzero, otherwise the second finite point is not represented by
 *   this affine formula;
 * - all buffers in ws have enough capacity for the padded intermediates.
 */
struct rat_point rat_conic_secant_second_point(struct rat_conic_secant_workspace *ws,
                                               struct rat_conic *conic,
                                               struct rat_point *curve_point,
                                               struct rat_point *given_point,
                                               struct rat_poly *two)
{
  rat_poly_sub_general(&(ws->op_ws), &(ws->dx),
                       &(given_point->x), &(curve_point->x));
  rat_poly_sub_general(&(ws->op_ws), &(ws->dy),
                       &(given_point->y), &(curve_point->y));

  rat_poly_mul_general(&(ws->op_ws), &(ws->dx2), &(ws->dx), &(ws->dx));
  rat_poly_mul_general(&(ws->op_ws), &(ws->dy2), &(ws->dy), &(ws->dy));
  rat_poly_mul_general(&(ws->op_ws), &(ws->dxdy), &(ws->dx), &(ws->dy));

  rat_poly_mul_general(&(ws->op_ws), &(ws->quad_A), &(conic->A), &(ws->dx2));
  rat_poly_mul_general(&(ws->op_ws), &(ws->quad_B), &(conic->B), &(ws->dxdy));
  rat_poly_mul_general(&(ws->op_ws), &(ws->quad_C), &(conic->C), &(ws->dy2));
  rat_poly_add_general(&(ws->op_ws), &(ws->quad_sum),
                       &(ws->quad_A), &(ws->quad_B));
  rat_poly_add_general(&(ws->op_ws), &(ws->quad),
                       &(ws->quad_sum), &(ws->quad_C));

  rat_poly_mul_general(&(ws->op_ws), &(ws->x0_dx),
                       &(curve_point->x), &(ws->dx));
  rat_poly_mul_general(&(ws->op_ws), &(ws->y0_dy),
                       &(curve_point->y), &(ws->dy));
  rat_poly_mul_general(&(ws->op_ws), &(ws->x0_dy),
                       &(curve_point->x), &(ws->dy));
  rat_poly_mul_general(&(ws->op_ws), &(ws->y0_dx),
                       &(curve_point->y), &(ws->dx));
  rat_poly_add_general(&(ws->op_ws), &(ws->xy_cross),
                       &(ws->x0_dy), &(ws->y0_dx));

  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_A_raw),
                       &(conic->A), &(ws->x0_dx));
  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_A),
                       two, &(ws->linear_A_raw));
  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_B),
                       &(conic->B), &(ws->xy_cross));
  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_C_raw),
                       &(conic->C), &(ws->y0_dy));
  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_C),
                       two, &(ws->linear_C_raw));
  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_D),
                       &(conic->D), &(ws->dx));
  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_E),
                       &(conic->E), &(ws->dy));

  rat_poly_add_general(&(ws->op_ws), &(ws->linear_sum1),
                       &(ws->linear_A), &(ws->linear_B));
  rat_poly_add_general(&(ws->op_ws), &(ws->linear_sum2),
                       &(ws->linear_sum1), &(ws->linear_C));
  rat_poly_add_general(&(ws->op_ws), &(ws->linear_sum3),
                       &(ws->linear_sum2), &(ws->linear_D));
  rat_poly_add_general(&(ws->op_ws), &(ws->linear),
                       &(ws->linear_sum3), &(ws->linear_E));

  rat_poly_neg(&(ws->neg_linear), &(ws->linear));
  rat_poly_div_general(&(ws->op_ws), &(ws->scale),
                       &(ws->neg_linear), &(ws->quad));

  rat_poly_mul_general(&(ws->op_ws), &(ws->scale_dx),
                       &(ws->scale), &(ws->dx));
  rat_poly_mul_general(&(ws->op_ws), &(ws->scale_dy),
                       &(ws->scale), &(ws->dy));
  rat_poly_add_general(&(ws->op_ws), &(ws->out.x),
                       &(curve_point->x), &(ws->scale_dx));
  rat_poly_add_general(&(ws->op_ws), &(ws->out.y),
                       &(curve_point->y), &(ws->scale_dy));

  return ws->out;
}

/*
 * Parabola-specialized version of the same secant construction.
 *
 * The parabola is represented by
 *
 *   P(t) = vertex
 *        + axial_scale * t^2 * (dir_x, dir_y)
 *        + lateral_scale * t * (-dir_y, dir_x).
 *
 * Let q=(x-vx,y-vy), a=axial_scale, b=lateral_scale,
 * dx=dir_x, dy=dir_y, N=dx^2+dy^2,
 *
 *   L1 = dx*qx + dy*qy
 *   L2 = dx*qy - dy*qx.
 *
 * The raw parabola equation is
 *
 *   a*N*L2^2 - b^2*N^2*L1 = 0.
 *
 * For the secant line P(s)=P0+s*(Q-P0), and assuming P0 is already on the
 * parabola, the other finite intersection is again s=-linear/quad with
 *
 *   linear = 2*a*N*L2(P0)*L2(d) - b^2*N^2*L1(d)
 *   quad   = a*N*L2(d)^2.
 *
 * This avoids expanding the parabola into full A..F conic coefficients.
 */
struct rat_point rat_parabola_secant_second_point(struct rat_parabola_secant_workspace *ws,
                                                  struct rat_parabola *p,
                                                  struct rat_point *curve_point,
                                                  struct rat_point *given_point,
                                                  struct rat_poly *two)
{
  rat_poly_sub_general(&(ws->op_ws), &(ws->line_dx),
                       &(given_point->x), &(curve_point->x));
  rat_poly_sub_general(&(ws->op_ws), &(ws->line_dy),
                       &(given_point->y), &(curve_point->y));
  rat_poly_sub_general(&(ws->op_ws), &(ws->rel_x),
                       &(curve_point->x), &(p->vertex.x));
  rat_poly_sub_general(&(ws->op_ws), &(ws->rel_y),
                       &(curve_point->y), &(p->vertex.y));

  rat_poly_mul_general(&(ws->op_ws), &(ws->dir_x2),
                       &(p->dir_x), &(p->dir_x));
  rat_poly_mul_general(&(ws->op_ws), &(ws->dir_y2),
                       &(p->dir_y), &(p->dir_y));
  rat_poly_add_general(&(ws->op_ws), &(ws->dir_norm),
                       &(ws->dir_x2), &(ws->dir_y2));
  rat_poly_mul_general(&(ws->op_ws), &(ws->dir_norm2),
                       &(ws->dir_norm), &(ws->dir_norm));
  rat_poly_mul_general(&(ws->op_ws), &(ws->axial_dir_norm),
                       &(p->axial_scale), &(ws->dir_norm));
  rat_poly_mul_general(&(ws->op_ws), &(ws->lateral2),
                       &(p->lateral_scale), &(p->lateral_scale));
  rat_poly_mul_general(&(ws->op_ws), &(ws->lateral_norm2),
                       &(ws->lateral2), &(ws->dir_norm2));

  rat_poly_mul_general(&(ws->op_ws), &(ws->l20_left),
                       &(p->dir_x), &(ws->rel_y));
  rat_poly_mul_general(&(ws->op_ws), &(ws->l20_right),
                       &(p->dir_y), &(ws->rel_x));
  rat_poly_sub_general(&(ws->op_ws), &(ws->l20),
                       &(ws->l20_left), &(ws->l20_right));

  rat_poly_mul_general(&(ws->op_ws), &(ws->l1d_left),
                       &(p->dir_x), &(ws->line_dx));
  rat_poly_mul_general(&(ws->op_ws), &(ws->l1d_right),
                       &(p->dir_y), &(ws->line_dy));
  rat_poly_add_general(&(ws->op_ws), &(ws->l1d),
                       &(ws->l1d_left), &(ws->l1d_right));

  rat_poly_mul_general(&(ws->op_ws), &(ws->l2d_left),
                       &(p->dir_x), &(ws->line_dy));
  rat_poly_mul_general(&(ws->op_ws), &(ws->l2d_right),
                       &(p->dir_y), &(ws->line_dx));
  rat_poly_sub_general(&(ws->op_ws), &(ws->l2d),
                       &(ws->l2d_left), &(ws->l2d_right));

  rat_poly_mul_general(&(ws->op_ws), &(ws->l2d2),
                       &(ws->l2d), &(ws->l2d));
  rat_poly_mul_general(&(ws->op_ws), &(ws->quad),
                       &(ws->axial_dir_norm), &(ws->l2d2));

  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_axial_pre),
                       &(ws->axial_dir_norm), &(ws->l20));
  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_axial_raw),
                       &(ws->linear_axial_pre), &(ws->l2d));
  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_axial),
                       two, &(ws->linear_axial_raw));
  rat_poly_mul_general(&(ws->op_ws), &(ws->linear_lateral),
                       &(ws->lateral_norm2), &(ws->l1d));
  rat_poly_sub_general(&(ws->op_ws), &(ws->linear),
                       &(ws->linear_axial), &(ws->linear_lateral));

  rat_poly_neg(&(ws->neg_linear), &(ws->linear));
  rat_poly_div_general(&(ws->op_ws), &(ws->scale),
                       &(ws->neg_linear), &(ws->quad));

  rat_poly_mul_general(&(ws->op_ws), &(ws->scale_dx),
                       &(ws->scale), &(ws->line_dx));
  rat_poly_mul_general(&(ws->op_ws), &(ws->scale_dy),
                       &(ws->scale), &(ws->line_dy));
  rat_poly_add_general(&(ws->op_ws), &(ws->out.x),
                       &(curve_point->x), &(ws->scale_dx));
  rat_poly_add_general(&(ws->op_ws), &(ws->out.y),
                       &(curve_point->y), &(ws->scale_dy));

  return ws->out;
}
