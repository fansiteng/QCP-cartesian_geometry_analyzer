#include "rat_conic_secant_api.h"

/*@ include strategies "rat_conic_secant.strategies" */

/*
 * For a conic A*x^2 + B*x*y + C*y^2 + D*x + E*y + F = 0
 * and a known curve point P0, the second point on the secant through Q is
 * P0 + (-linear / quad) * (Q - P0).
 */
void rat_conic_secant_second_point(struct rat_conic_secant_workspace *ws,
                                   struct rat_point *out,
                                   struct rat_conic *conic,
                                   struct rat_point *curve_point,
                                   struct rat_point *given_point,
                                   struct rat_poly *two)
/*@ With cv curvev givenv twov
    Require rat_conic_secant_second_point_guard_Z(cv, curvev, givenv, twov) &&
            rat_conic_store_Z(conic, cv) *
            rat_point_store_Z(curve_point, curvev) *
            rat_point_store_Z(given_point, givenv) *
            rat_poly_store_Z(two, twov) *
            rat_point_store_undef_Z(out) *
            rat_conic_secant_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_conic_secant_second_point_spec_R(cv, curvev, givenv, twov, rv) &&
             rat_conic_secant_second_point_result_Z(ws, out, conic, curve_point, given_point, two,
                                                    cv, curvev, givenv, twov, rv)
*/
{
  rat_poly_sub(&(ws->op_dx), &(ws->dx), &(given_point->x), &(curve_point->x));
  rat_poly_sub(&(ws->op_dy), &(ws->dy), &(given_point->y), &(curve_point->y));

  rat_poly_square(&(ws->dx2), &(ws->dx));
  rat_poly_square(&(ws->dy2), &(ws->dy));
  rat_poly_mul(&(ws->dxdy), &(ws->dx), &(ws->dy));

  rat_poly_mul(&(ws->quad_A), &(conic->A), &(ws->dx2));
  rat_poly_mul(&(ws->quad_B), &(conic->B), &(ws->dxdy));
  rat_poly_mul(&(ws->quad_C), &(conic->C), &(ws->dy2));
  rat_poly_add(&(ws->op_quad_sum), &(ws->quad_sum), &(ws->quad_A), &(ws->quad_B));
  rat_poly_add(&(ws->op_quad), &(ws->quad), &(ws->quad_sum), &(ws->quad_C));

  rat_poly_mul(&(ws->x0_dx), &(curve_point->x), &(ws->dx));
  rat_poly_mul(&(ws->y0_dy), &(curve_point->y), &(ws->dy));
  rat_poly_mul(&(ws->x0_dy), &(curve_point->x), &(ws->dy));
  rat_poly_mul(&(ws->y0_dx), &(curve_point->y), &(ws->dx));
  rat_poly_add(&(ws->op_xy_cross), &(ws->xy_cross), &(ws->x0_dy), &(ws->y0_dx));

  rat_poly_mul(&(ws->linear_A_raw), &(conic->A), &(ws->x0_dx));
  rat_poly_mul(&(ws->linear_A), two, &(ws->linear_A_raw));
  rat_poly_mul(&(ws->linear_B), &(conic->B), &(ws->xy_cross));
  rat_poly_mul(&(ws->linear_C_raw), &(conic->C), &(ws->y0_dy));
  rat_poly_mul(&(ws->linear_C), two, &(ws->linear_C_raw));
  rat_poly_mul(&(ws->linear_D), &(conic->D), &(ws->dx));
  rat_poly_mul(&(ws->linear_E), &(conic->E), &(ws->dy));

  rat_poly_add(&(ws->op_linear_sum1), &(ws->linear_sum1), &(ws->linear_A), &(ws->linear_B));
  rat_poly_add(&(ws->op_linear_sum2), &(ws->linear_sum2), &(ws->linear_sum1), &(ws->linear_C));
  rat_poly_add(&(ws->op_linear_sum3), &(ws->linear_sum3), &(ws->linear_sum2), &(ws->linear_D));
  rat_poly_add(&(ws->op_linear), &(ws->linear), &(ws->linear_sum3), &(ws->linear_E));

  rat_poly_neg(&(ws->neg_linear), &(ws->linear));
  rat_poly_div(&(ws->scale), &(ws->neg_linear), &(ws->quad));

  rat_poly_mul(&(ws->scale_dx), &(ws->scale), &(ws->dx));
  rat_poly_mul(&(ws->scale_dy), &(ws->scale), &(ws->dy));
  rat_poly_add(&(ws->op_out_x), &(out->x), &(curve_point->x), &(ws->scale_dx));
  rat_poly_add(&(ws->op_out_y), &(out->y), &(curve_point->y), &(ws->scale_dy));
}

/*
 * Parabola-specialized secant formula.  It computes the same
 * P0 + (-linear / quad) * (Q - P0) shape without first materializing the
 * full conic coefficients of the parabola.
 */
void rat_parabola_secant_second_point(struct rat_parabola_secant_workspace *ws,
                                      struct rat_point *out,
                                      struct rat_parabola *p,
                                      struct rat_point *curve_point,
                                      struct rat_point *given_point,
                                      struct rat_poly *two)
/*@ With pv curvev givenv twov
    Require rat_parabola_secant_second_point_guard_Z(pv, curvev, givenv, twov) &&
            rat_parabola_store_Z(p, pv) *
            rat_point_store_Z(curve_point, curvev) *
            rat_point_store_Z(given_point, givenv) *
            rat_poly_store_Z(two, twov) *
            rat_point_store_undef_Z(out) *
            rat_parabola_secant_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_parabola_secant_second_point_spec_R(pv, curvev, givenv, twov, rv) &&
             rat_parabola_secant_second_point_result_Z(ws, out, p, curve_point, given_point, two,
                                                       pv, curvev, givenv, twov, rv)
*/
{
  rat_poly_sub(&(ws->op_line_dx), &(ws->line_dx), &(given_point->x), &(curve_point->x));
  rat_poly_sub(&(ws->op_line_dy), &(ws->line_dy), &(given_point->y), &(curve_point->y));
  rat_poly_sub(&(ws->op_rel_x), &(ws->rel_x), &(curve_point->x), &(p->vertex.x));
  rat_poly_sub(&(ws->op_rel_y), &(ws->rel_y), &(curve_point->y), &(p->vertex.y));

  rat_poly_square(&(ws->dir_x2), &(p->dir_x));
  rat_poly_square(&(ws->dir_y2), &(p->dir_y));
  rat_poly_add(&(ws->op_dir_norm), &(ws->dir_norm), &(ws->dir_x2), &(ws->dir_y2));
  rat_poly_square(&(ws->dir_norm2), &(ws->dir_norm));
  rat_poly_mul(&(ws->axial_dir_norm), &(p->axial_scale), &(ws->dir_norm));
  rat_poly_square(&(ws->lateral2), &(p->lateral_scale));
  rat_poly_mul(&(ws->lateral_norm2), &(ws->lateral2), &(ws->dir_norm2));

  rat_poly_mul(&(ws->l20_left), &(p->dir_x), &(ws->rel_y));
  rat_poly_mul(&(ws->l20_right), &(p->dir_y), &(ws->rel_x));
  rat_poly_sub(&(ws->op_l20), &(ws->l20), &(ws->l20_left), &(ws->l20_right));

  rat_poly_mul(&(ws->l1d_left), &(p->dir_x), &(ws->line_dx));
  rat_poly_mul(&(ws->l1d_right), &(p->dir_y), &(ws->line_dy));
  rat_poly_add(&(ws->op_l1d), &(ws->l1d), &(ws->l1d_left), &(ws->l1d_right));

  rat_poly_mul(&(ws->l2d_left), &(p->dir_x), &(ws->line_dy));
  rat_poly_mul(&(ws->l2d_right), &(p->dir_y), &(ws->line_dx));
  rat_poly_sub(&(ws->op_l2d), &(ws->l2d), &(ws->l2d_left), &(ws->l2d_right));

  rat_poly_square(&(ws->l2d2), &(ws->l2d));
  rat_poly_mul(&(ws->quad), &(ws->axial_dir_norm), &(ws->l2d2));

  rat_poly_mul(&(ws->linear_axial_pre), &(ws->axial_dir_norm), &(ws->l20));
  rat_poly_mul(&(ws->linear_axial_raw), &(ws->linear_axial_pre), &(ws->l2d));
  rat_poly_mul(&(ws->linear_axial), two, &(ws->linear_axial_raw));
  rat_poly_mul(&(ws->linear_lateral), &(ws->lateral_norm2), &(ws->l1d));
  rat_poly_sub(&(ws->op_linear), &(ws->linear), &(ws->linear_axial), &(ws->linear_lateral));

  rat_poly_neg(&(ws->neg_linear), &(ws->linear));
  rat_poly_div(&(ws->scale), &(ws->neg_linear), &(ws->quad));

  rat_poly_mul(&(ws->scale_dx), &(ws->scale), &(ws->line_dx));
  rat_poly_mul(&(ws->scale_dy), &(ws->scale), &(ws->line_dy));
  rat_poly_add(&(ws->op_out_x), &(out->x), &(curve_point->x), &(ws->scale_dx));
  rat_poly_add(&(ws->op_out_y), &(out->y), &(curve_point->y), &(ws->scale_dy));
}
