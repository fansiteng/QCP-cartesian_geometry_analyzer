#include "rat_parabola_api.h"

/*@ include strategies "rat_parabola.strategies" */

void rat_parabola_from_coeffs(struct rat_parabola *out,
                              struct rat_point *vertex,
                              struct rat_poly *axial_scale,
                              struct rat_poly *lateral_scale,
                              struct rat_poly *dir_x,
                              struct rat_poly *dir_y)
/*@ With vv av lv dxv dyv
    Require rat_point_store_Z(vertex, vv) *
            rat_poly_store_Z(axial_scale, av) *
            rat_poly_store_Z(lateral_scale, lv) *
            rat_poly_store_Z(dir_x, dxv) *
            rat_poly_store_Z(dir_y, dyv) *
            rat_parabola_store_undef_Z(out)
    Ensure exists outv,
             rat_parabola_from_coeffs_spec_Z(vv, av, lv, dxv, dyv, outv) &&
             rat_point_store_Z(vertex, vv) *
             rat_poly_store_Z(axial_scale, av) *
             rat_poly_store_Z(lateral_scale, lv) *
             rat_poly_store_Z(dir_x, dxv) *
             rat_poly_store_Z(dir_y, dyv) *
             rat_parabola_store_Z(out, outv)
*/
{
  /*@ Assert
        store(&vertex, struct rat_point*, vertex@pre) *
        store(&axial_scale, struct rat_poly*, axial_scale@pre) *
        store(&lateral_scale, struct rat_poly*, lateral_scale@pre) *
        store(&dir_x, struct rat_poly*, dir_x@pre) *
        store(&dir_y, struct rat_poly*, dir_y@pre) *
        store(&out, struct rat_parabola*, out@pre) *
        rat_poly_store_Z(&(vertex->x), rpt_x(vv)) *
        rat_poly_store_Z(&(vertex->y), rpt_y(vv)) *
        rat_poly_store_Z(axial_scale, av) *
        rat_poly_store_Z(lateral_scale, lv) *
        rat_poly_store_Z(dir_x, dxv) *
        rat_poly_store_Z(dir_y, dyv) *
        rat_poly_store_undef_Z(&(out->vertex.x)) *
        rat_poly_store_undef_Z(&(out->vertex.y)) *
        rat_poly_store_undef_Z(&(out->axial_scale)) *
        rat_poly_store_undef_Z(&(out->lateral_scale)) *
        rat_poly_store_undef_Z(&(out->dir_x)) *
        rat_poly_store_undef_Z(&(out->dir_y))
  */
  rat_poly_copy(&(out->vertex.x), &(vertex->x));
  rat_poly_copy(&(out->vertex.y), &(vertex->y));
  rat_poly_copy(&(out->axial_scale), axial_scale);
  rat_poly_copy(&(out->lateral_scale), lateral_scale);
  rat_poly_copy(&(out->dir_x), dir_x);
  rat_poly_copy(&(out->dir_y), dir_y);
}

/*
 * P(t) = vertex
 *      + axial_scale * t^2 * (dir_x, dir_y)
 *      + lateral_scale * t * (-dir_y, dir_x).
 */
void rat_parabola_param_point(struct rat_parabola_param_workspace *ws,
                              struct rat_point *out,
                              struct rat_parabola *p,
                              struct rat_poly *t)
/*@ With pv tv
    Require rat_parabola_param_point_guard_Z(pv, tv) &&
            rat_parabola_store_Z(p, pv) *
            rat_poly_store_Z(t, tv) *
            rat_point_store_undef_Z(out) *
            rat_parabola_param_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_parabola_param_point_spec_R(pv, tv, rv) &&
             rat_parabola_param_result_Z(ws, out, p, t, pv, tv, rv)
*/
{
  rat_poly_square(&(ws->t2), t);
  rat_poly_mul(&(ws->axial_t2), &(p->axial_scale), &(ws->t2));
  rat_poly_mul(&(ws->lateral_t), &(p->lateral_scale), t);

  rat_poly_mul(&(ws->axial_x), &(ws->axial_t2), &(p->dir_x));
  rat_poly_mul(&(ws->lateral_x), &(ws->lateral_t), &(p->dir_y));
  rat_poly_sub(&(ws->op_x_shift), &(ws->x_shift), &(ws->axial_x), &(ws->lateral_x));
  rat_poly_add(&(ws->op_out_x), &(out->x), &(p->vertex.x), &(ws->x_shift));

  rat_poly_mul(&(ws->axial_y), &(ws->axial_t2), &(p->dir_y));
  rat_poly_mul(&(ws->lateral_y), &(ws->lateral_t), &(p->dir_x));
  rat_poly_add(&(ws->op_y_shift), &(ws->y_shift), &(ws->axial_y), &(ws->lateral_y));
  rat_poly_add(&(ws->op_out_y), &(out->y), &(p->vertex.y), &(ws->y_shift));
}

/*
 * Raw parabola conic:
 *   L1 = dx*(x-vx) + dy*(y-vy)
 *   L2 = dx*(y-vy) - dy*(x-vx)
 *   N  = dx^2 + dy^2
 *   axial_scale*N*L2^2 - lateral_scale^2*N^2*L1 = 0.
 */
void rat_parabola_conic_coeffs(struct rat_parabola_conic_coeffs_workspace *ws,
                               struct rat_conic *out,
                               struct rat_parabola *p,
                               struct rat_poly *zero,
                               struct rat_poly *two)
/*@ With pv zerov twov
    Require rat_parabola_conic_coeffs_guard_Z(pv, zerov, twov) &&
            rat_parabola_store_Z(p, pv) *
            rat_poly_store_Z(zero, zerov) *
            rat_poly_store_Z(two, twov) *
            rat_conic_store_undef_Z(out) *
            rat_parabola_conic_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_parabola_conic_coeffs_spec_R(pv, zerov, twov, rv) &&
             rat_parabola_conic_coeffs_result_Z(ws, out, p, zero, two, pv, zerov, twov, rv)
*/
{
  rat_poly_square(&(ws->dir_x2), &(p->dir_x));
  rat_poly_square(&(ws->dir_y2), &(p->dir_y));
  rat_poly_mul(&(ws->dir_xy), &(p->dir_x), &(p->dir_y));
  rat_poly_add(&(ws->op_dir_norm), &(ws->dir_norm), &(ws->dir_x2), &(ws->dir_y2));
  rat_poly_square(&(ws->dir_norm2), &(ws->dir_norm));
  rat_poly_mul(&(ws->axial_dir_norm), &(p->axial_scale), &(ws->dir_norm));
  rat_poly_square(&(ws->lateral2), &(p->lateral_scale));
  rat_poly_mul(&(ws->lateral_norm2), &(ws->lateral2), &(ws->dir_norm2));

  rat_poly_mul(&(ws->vertex_dot_x), &(p->dir_x), &(p->vertex.x));
  rat_poly_mul(&(ws->vertex_dot_y), &(p->dir_y), &(p->vertex.y));
  rat_poly_add(&(ws->op_vertex_dot), &(ws->vertex_dot), &(ws->vertex_dot_x), &(ws->vertex_dot_y));
  rat_poly_mul(&(ws->vertex_cross_x), &(p->dir_y), &(p->vertex.x));
  rat_poly_mul(&(ws->vertex_cross_y), &(p->dir_x), &(p->vertex.y));
  rat_poly_sub(&(ws->op_vertex_cross), &(ws->vertex_cross), &(ws->vertex_cross_x), &(ws->vertex_cross_y));
  rat_poly_square(&(ws->vertex_cross2), &(ws->vertex_cross));

  rat_poly_mul(&(out->A), &(ws->axial_dir_norm), &(ws->dir_y2));
  rat_poly_mul(&(ws->raw_b_base), &(ws->axial_dir_norm), &(ws->dir_xy));
  rat_poly_mul(&(ws->raw_b_twice), two, &(ws->raw_b_base));
  rat_poly_sub(&(ws->op_raw_b), &(out->B), zero, &(ws->raw_b_twice));
  rat_poly_mul(&(out->C), &(ws->axial_dir_norm), &(ws->dir_x2));

  rat_poly_mul(&(ws->raw_d_left_seed), &(ws->axial_dir_norm), &(p->dir_y));
  rat_poly_mul(&(ws->raw_d_left_core), &(ws->raw_d_left_seed), &(ws->vertex_cross));
  rat_poly_mul(&(ws->raw_d_left_twice), two, &(ws->raw_d_left_core));
  rat_poly_sub(&(ws->op_raw_d_left), &(ws->raw_d_left), zero, &(ws->raw_d_left_twice));
  rat_poly_mul(&(ws->raw_d_right), &(ws->lateral_norm2), &(p->dir_x));
  rat_poly_sub(&(ws->op_raw_d), &(out->D), &(ws->raw_d_left), &(ws->raw_d_right));

  rat_poly_mul(&(ws->raw_e_left_seed), &(ws->axial_dir_norm), &(p->dir_x));
  rat_poly_mul(&(ws->raw_e_left_core), &(ws->raw_e_left_seed), &(ws->vertex_cross));
  rat_poly_mul(&(ws->raw_e_left), two, &(ws->raw_e_left_core));
  rat_poly_mul(&(ws->raw_e_right), &(ws->lateral_norm2), &(p->dir_y));
  rat_poly_sub(&(ws->op_raw_e), &(out->E), &(ws->raw_e_left), &(ws->raw_e_right));

  rat_poly_mul(&(ws->raw_f_left), &(ws->axial_dir_norm), &(ws->vertex_cross2));
  rat_poly_mul(&(ws->raw_f_right), &(ws->lateral_norm2), &(ws->vertex_dot));
  rat_poly_add(&(ws->op_raw_f), &(out->F), &(ws->raw_f_left), &(ws->raw_f_right));
}
