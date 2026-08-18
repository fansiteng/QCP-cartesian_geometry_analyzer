#include "rat_hyperbola_api.h"

/*@ include strategies "rat_hyperbola.strategies" */

/*
 * Constructor layer.
 * The caller provides the center point and the four basis/scale fractions.
 */
void rat_hyperbola_from_coeffs(struct rat_hyperbola *out,
                             struct rat_point *center,
                             struct rat_poly *real_scale,
                             struct rat_poly *imag_scale,
                             struct rat_poly *dir_x,
                             struct rat_poly *dir_y)
/*@ With cv rv iv dxv dyv
    Require rat_point_store_Z(center, cv) *
            rat_poly_store_Z(real_scale, rv) *
            rat_poly_store_Z(imag_scale, iv) *
            rat_poly_store_Z(dir_x, dxv) *
            rat_poly_store_Z(dir_y, dyv) *
            rat_hyperbola_store_undef_Z(out)
    Ensure exists outv,
             rat_hyperbola_from_coeffs_spec_Z(cv, rv, iv, dxv, dyv, outv) &&
             rat_point_store_Z(center, cv) *
             rat_poly_store_Z(real_scale, rv) *
             rat_poly_store_Z(imag_scale, iv) *
             rat_poly_store_Z(dir_x, dxv) *
             rat_poly_store_Z(dir_y, dyv) *
             rat_hyperbola_store_Z(out, outv)
*/
{
  /* constructor block: open the destination hyperbola directly to rat_poly fields. */
  /*@ Assert
        store(&center, struct rat_point*, center@pre) *
        store(&real_scale, struct rat_poly*, real_scale@pre) *
        store(&imag_scale, struct rat_poly*, imag_scale@pre) *
        store(&dir_x, struct rat_poly*, dir_x@pre) *
        store(&dir_y, struct rat_poly*, dir_y@pre) *
        store(&out, struct rat_hyperbola*, out@pre) *
        rat_poly_store_Z(&(center->x), rpt_x(cv)) *
        rat_poly_store_Z(&(center->y), rpt_y(cv)) *
        rat_poly_store_Z(real_scale, rv) *
        rat_poly_store_Z(imag_scale, iv) *
        rat_poly_store_Z(dir_x, dxv) *
        rat_poly_store_Z(dir_y, dyv) *
        rat_poly_store_undef_Z(&(out->center.x)) *
        rat_poly_store_undef_Z(&(out->center.y)) *
        rat_poly_store_undef_Z(&(out->real_scale)) *
        rat_poly_store_undef_Z(&(out->imag_scale)) *
        rat_poly_store_undef_Z(&(out->dir_x)) *
        rat_poly_store_undef_Z(&(out->dir_y))
  */
  rat_poly_copy(&(out->center.x), &(center->x));
  rat_poly_copy(&(out->center.y), &(center->y));
  rat_poly_copy(&(out->real_scale), real_scale);
  rat_poly_copy(&(out->imag_scale), imag_scale);
  rat_poly_copy(&(out->dir_x), dir_x);
  rat_poly_copy(&(out->dir_y), dir_y);
}

/*
 * Rational parameterization:
 *   alpha = (1 + t^2) / (1 - t^2)
 *   beta  = 2t / (1 - t^2)
 *   P = center + alpha * real_scale * (dir_x, dir_y)
 *             + beta  * imag_scale * (-dir_y, dir_x)
 */
void rat_hyperbola_param_point(struct rat_hyperbola_param_workspace *ws,
                             struct rat_point *out,
                             struct rat_hyperbola *e,
                             struct rat_poly *t,
                             struct rat_poly *one,
                             struct rat_poly *two)
/*@ With ev tv onev twov
    Require rat_hyperbola_param_point_guard_Z(ev, tv, onev, twov) &&
            rat_hyperbola_store_Z(e, ev) *
            rat_poly_store_Z(t, tv) *
            rat_poly_store_Z(one, onev) *
            rat_poly_store_Z(two, twov) *
            rat_point_store_undef_Z(out) *
            rat_hyperbola_param_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_hyperbola_param_point_spec_R(ev, tv, onev, twov, rv) &&
             rat_hyperbola_param_point_result_Z(ws, out, e, t, one, two,
                                              rv, ev, tv, onev, twov)
*/
{
  /* basis block: build t2, 1+t2, 1-t2, 2t. */
  rat_poly_square(&(ws->t2), t);
  rat_poly_add(&(ws->op_one_plus_t2), &(ws->one_plus_t2), one, &(ws->t2));
  rat_poly_sub(&(ws->op_one_minus_t2), &(ws->one_minus_t2), one, &(ws->t2));
  rat_poly_mul(&(ws->two_t), two, t);

  /* alpha/beta block: divide, then scale by real/imag factors. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_param_workspace*, ws@pre) *
        store(&out, struct rat_point*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&t, struct rat_poly*, t@pre) *
        store(&one, struct rat_poly*, one@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_param_point_guard_Z(ev, tv, onev, twov) &&
        rat_poly_add_guard_Z(
          rpt_x(rhv_center(ev)),
          rat_hyperbola_param_x_shift_val_Z(ev, tv, onev, twov)) &&
        rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
        rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
        rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev)) *
        rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
        rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
        rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
        rat_poly_store_Z(t, tv) *
        rat_poly_store_Z(one, onev) *
        rat_poly_store_Z(two, twov) *
        rat_point_store_undef_Z(out) *
        rat_poly_store_Z(&(ws->t2), rat_hyperbola_param_t2_val_Z(tv)) *
        rat_poly_store_Z(&(ws->one_plus_t2), rat_hyperbola_param_one_plus_t2_val_Z(tv, onev)) *
        rat_poly_store_Z(&(ws->one_minus_t2), rat_hyperbola_param_one_minus_t2_val_Z(tv, onev)) *
        rat_poly_store_Z(&(ws->two_t), rat_hyperbola_param_two_t_val_Z(tv, twov)) *
        rat_poly_add_workspace_result_Z(&(ws->op_one_plus_t2), onev, rat_hyperbola_param_t2_val_Z(tv)) *
        rat_poly_sub_workspace_result_Z(&(ws->op_one_minus_t2), onev, rat_hyperbola_param_t2_val_Z(tv)) *
        rat_poly_store_undef_Z(&(ws->alpha)) *
        rat_poly_store_undef_Z(&(ws->beta)) *
        rat_poly_store_undef_Z(&(ws->real_alpha)) *
        rat_poly_store_undef_Z(&(ws->imag_beta)) *
        rat_poly_store_undef_Z(&(ws->real_x)) *
        rat_poly_store_undef_Z(&(ws->imag_x)) *
        rat_poly_store_undef_Z(&(ws->real_y)) *
        rat_poly_store_undef_Z(&(ws->imag_y)) *
        rat_poly_store_undef_Z(&(ws->x_shift)) *
        rat_poly_store_undef_Z(&(ws->y_shift)) *
        rat_poly_workspace_undef_Z(&(ws->op_x_shift)) *
        rat_poly_workspace_undef_Z(&(ws->op_out_x)) *
        rat_poly_workspace_undef_Z(&(ws->op_y_shift)) *
        rat_poly_workspace_undef_Z(&(ws->op_out_y))
  */
  rat_poly_div(&(ws->alpha), &(ws->one_plus_t2), &(ws->one_minus_t2));
  rat_poly_div(&(ws->beta), &(ws->two_t), &(ws->one_minus_t2));
  rat_poly_mul(&(ws->real_alpha), &(ws->alpha), &(e->real_scale));
  rat_poly_mul(&(ws->imag_beta), &(ws->beta), &(e->imag_scale));

  /* x block: build real_x, imag_x, x_shift, then finish out->x. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_param_workspace*, ws@pre) *
        store(&out, struct rat_point*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&t, struct rat_poly*, t@pre) *
        store(&one, struct rat_poly*, one@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_param_point_guard_Z(ev, tv, onev, twov) &&
        rat_hyperbola_store_Z(e, ev) *
        rat_poly_store_Z(t, tv) *
        rat_poly_store_Z(one, onev) *
        rat_poly_store_Z(two, twov) *
        rat_point_store_undef_Z(out) *
        rat_poly_store_Z(&(ws->t2), rat_hyperbola_param_t2_val_Z(tv)) *
        rat_poly_store_Z(&(ws->one_plus_t2), rat_hyperbola_param_one_plus_t2_val_Z(tv, onev)) *
        rat_poly_store_Z(&(ws->one_minus_t2), rat_hyperbola_param_one_minus_t2_val_Z(tv, onev)) *
        rat_poly_store_Z(&(ws->two_t), rat_hyperbola_param_two_t_val_Z(tv, twov)) *
        rat_poly_store_Z(&(ws->alpha), rat_hyperbola_param_alpha_val_Z(tv, onev)) *
        rat_poly_store_Z(&(ws->beta), rat_hyperbola_param_beta_val_Z(tv, onev, twov)) *
        rat_poly_store_Z(&(ws->real_alpha), rat_hyperbola_param_real_alpha_val_Z(ev, tv, onev)) *
        rat_poly_store_Z(&(ws->imag_beta), rat_hyperbola_param_imag_beta_val_Z(ev, tv, onev, twov)) *
        rat_poly_add_workspace_result_Z(&(ws->op_one_plus_t2), onev, rat_hyperbola_param_t2_val_Z(tv)) *
        rat_poly_sub_workspace_result_Z(&(ws->op_one_minus_t2), onev, rat_hyperbola_param_t2_val_Z(tv)) *
        rat_poly_store_undef_Z(&(ws->real_x)) *
        rat_poly_store_undef_Z(&(ws->imag_x)) *
        rat_poly_store_undef_Z(&(ws->x_shift)) *
        rat_poly_workspace_undef_Z(&(ws->op_x_shift)) *
        rat_poly_workspace_undef_Z(&(ws->op_out_x)) *
        rat_poly_store_undef_Z(&(ws->real_y)) *
        rat_poly_store_undef_Z(&(ws->imag_y)) *
        rat_poly_store_undef_Z(&(ws->y_shift)) *
        rat_poly_workspace_undef_Z(&(ws->op_y_shift)) *
        rat_poly_workspace_undef_Z(&(ws->op_out_y))
  */
  rat_poly_mul(&(ws->real_x), &(ws->real_alpha), &(e->dir_x));
  rat_poly_mul(&(ws->imag_x), &(ws->imag_beta), &(e->dir_y));
  rat_poly_sub(&(ws->op_x_shift), &(ws->x_shift), &(ws->real_x), &(ws->imag_x));
  /*@ Assert
        store(&ws, struct rat_hyperbola_param_workspace*, ws@pre) *
        store(&out, struct rat_point*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&t, struct rat_poly*, t@pre) *
        store(&one, struct rat_poly*, one@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_param_point_guard_Z(ev, tv, onev, twov) &&
        rat_hyperbola_store_Z(e, ev) *
        rat_poly_store_Z(t, tv) *
        rat_poly_store_Z(one, onev) *
        rat_poly_store_Z(two, twov) *
        rat_poly_store_Z(&(ws->t2), rat_hyperbola_param_t2_val_Z(tv)) *
        rat_poly_store_Z(&(ws->one_plus_t2), rat_hyperbola_param_one_plus_t2_val_Z(tv, onev)) *
        rat_poly_store_Z(&(ws->one_minus_t2), rat_hyperbola_param_one_minus_t2_val_Z(tv, onev)) *
        rat_poly_store_Z(&(ws->two_t), rat_hyperbola_param_two_t_val_Z(tv, twov)) *
        rat_poly_store_Z(&(ws->alpha), rat_hyperbola_param_alpha_val_Z(tv, onev)) *
        rat_poly_store_Z(&(ws->beta), rat_hyperbola_param_beta_val_Z(tv, onev, twov)) *
        rat_poly_store_Z(&(ws->real_alpha), rat_hyperbola_param_real_alpha_val_Z(ev, tv, onev)) *
        rat_poly_store_Z(&(ws->imag_beta), rat_hyperbola_param_imag_beta_val_Z(ev, tv, onev, twov)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_one_plus_t2),
          onev,
          rat_hyperbola_param_t2_val_Z(tv)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_one_minus_t2),
          onev,
          rat_hyperbola_param_t2_val_Z(tv)) *
        rat_poly_store_Z(&(ws->real_x), rat_hyperbola_param_real_x_val_Z(ev, tv, onev)) *
        rat_poly_store_Z(&(ws->imag_x), rat_hyperbola_param_imag_x_val_Z(ev, tv, onev, twov)) *
        rat_poly_store_Z(&(ws->x_shift), rat_hyperbola_param_x_shift_val_Z(ev, tv, onev, twov)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_x_shift),
          rat_hyperbola_param_real_x_val_Z(ev, tv, onev),
          rat_hyperbola_param_imag_x_val_Z(ev, tv, onev, twov)) *
        rat_poly_store_undef_Z(&(out->x)) *
        rat_poly_store_undef_Z(&(out->y)) *
        rat_poly_workspace_undef_Z(&(ws->op_out_x)) *
        rat_poly_store_undef_Z(&(ws->real_y)) *
        rat_poly_store_undef_Z(&(ws->imag_y)) *
        rat_poly_store_undef_Z(&(ws->y_shift)) *
        rat_poly_workspace_undef_Z(&(ws->op_y_shift)) *
        rat_poly_workspace_undef_Z(&(ws->op_out_y))
  */
  rat_poly_add(&(ws->op_out_x), &(out->x), &(e->center.x), &(ws->x_shift));

  /* y block: finish the remaining coordinate from the same alpha/beta basis. */
  /*@ Assert
         store(&ws, struct rat_hyperbola_param_workspace*, ws@pre) *
         store(&out, struct rat_point*, out@pre) *
         store(&e, struct rat_hyperbola*, e@pre) *
         store(&t, struct rat_poly*, t@pre) *
         store(&one, struct rat_poly*, one@pre) *
         store(&two, struct rat_poly*, two@pre) *
         rat_hyperbola_param_point_guard_Z(ev, tv, onev, twov) &&
         rat_poly_add_guard_Z(
           rpt_y(rhv_center(ev)),
           rat_hyperbola_param_y_shift_val_Z(ev, tv, onev, twov)) &&
         rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
         rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
         rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev)) *
         rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
         rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
         rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
         rat_poly_store_Z(t, tv) *
         rat_poly_store_Z(one, onev) *
         rat_poly_store_Z(two, twov) *
         rat_poly_store_Z(&(ws->t2), rat_hyperbola_param_t2_val_Z(tv)) *
         rat_poly_store_Z(&(ws->one_plus_t2), rat_hyperbola_param_one_plus_t2_val_Z(tv, onev)) *
         rat_poly_store_Z(&(ws->one_minus_t2), rat_hyperbola_param_one_minus_t2_val_Z(tv, onev)) *
         rat_poly_store_Z(&(ws->two_t), rat_hyperbola_param_two_t_val_Z(tv, twov)) *
         rat_poly_store_Z(&(ws->alpha), rat_hyperbola_param_alpha_val_Z(tv, onev)) *
         rat_poly_store_Z(&(ws->beta), rat_hyperbola_param_beta_val_Z(tv, onev, twov)) *
         rat_poly_store_Z(&(ws->real_alpha), rat_hyperbola_param_real_alpha_val_Z(ev, tv, onev)) *
         rat_poly_store_Z(&(ws->imag_beta), rat_hyperbola_param_imag_beta_val_Z(ev, tv, onev, twov)) *
         rat_poly_add_workspace_result_Z(
           &(ws->op_one_plus_t2),
           onev,
           rat_hyperbola_param_t2_val_Z(tv)) *
         rat_poly_sub_workspace_result_Z(
           &(ws->op_one_minus_t2),
           onev,
           rat_hyperbola_param_t2_val_Z(tv)) *
         rat_poly_store_Z(&(ws->real_x), rat_hyperbola_param_real_x_val_Z(ev, tv, onev)) *
         rat_poly_store_Z(&(ws->imag_x), rat_hyperbola_param_imag_x_val_Z(ev, tv, onev, twov)) *
         rat_poly_store_Z(&(ws->x_shift), rat_hyperbola_param_x_shift_val_Z(ev, tv, onev, twov)) *
         rat_poly_sub_workspace_result_Z(
           &(ws->op_x_shift),
           rat_hyperbola_param_real_x_val_Z(ev, tv, onev),
           rat_hyperbola_param_imag_x_val_Z(ev, tv, onev, twov)) *
         rat_poly_add_workspace_result_Z(
           &(ws->op_out_x),
           rpt_x(rhv_center(ev)),
           rat_hyperbola_param_x_shift_val_Z(ev, tv, onev, twov)) *
         rat_poly_store_Z(
           &(out->x),
           rat_poly_add_val_Z(
             rpt_x(rhv_center(ev)),
             rat_hyperbola_param_x_shift_val_Z(ev, tv, onev, twov))) *
         rat_poly_store_undef_Z(&(out->y)) *
         rat_poly_store_undef_Z(&(ws->real_y)) *
         rat_poly_store_undef_Z(&(ws->imag_y)) *
         rat_poly_store_undef_Z(&(ws->y_shift)) *
         rat_poly_workspace_undef_Z(&(ws->op_y_shift)) *
         rat_poly_workspace_undef_Z(&(ws->op_out_y))
  */
  rat_poly_mul(&(ws->real_y), &(ws->real_alpha), &(e->dir_y));
  rat_poly_mul(&(ws->imag_y), &(ws->imag_beta), &(e->dir_x));
  rat_poly_add(&(ws->op_y_shift), &(ws->y_shift), &(ws->real_y), &(ws->imag_y));
  /*@ Assert
         store(&ws, struct rat_hyperbola_param_workspace*, ws@pre) *
         store(&out, struct rat_point*, out@pre) *
         store(&e, struct rat_hyperbola*, e@pre) *
         store(&t, struct rat_poly*, t@pre) *
         store(&one, struct rat_poly*, one@pre) *
         store(&two, struct rat_poly*, two@pre) *
         rat_hyperbola_param_point_guard_Z(ev, tv, onev, twov) &&
         rat_hyperbola_store_Z(e, ev) *
         rat_poly_store_Z(t, tv) *
         rat_poly_store_Z(one, onev) *
         rat_poly_store_Z(two, twov) *
         rat_poly_store_Z(&(ws->t2), rat_hyperbola_param_t2_val_Z(tv)) *
         rat_poly_store_Z(&(ws->one_plus_t2), rat_hyperbola_param_one_plus_t2_val_Z(tv, onev)) *
         rat_poly_store_Z(&(ws->one_minus_t2), rat_hyperbola_param_one_minus_t2_val_Z(tv, onev)) *
         rat_poly_store_Z(&(ws->two_t), rat_hyperbola_param_two_t_val_Z(tv, twov)) *
         rat_poly_store_Z(&(ws->alpha), rat_hyperbola_param_alpha_val_Z(tv, onev)) *
         rat_poly_store_Z(&(ws->beta), rat_hyperbola_param_beta_val_Z(tv, onev, twov)) *
         rat_poly_store_Z(&(ws->real_alpha), rat_hyperbola_param_real_alpha_val_Z(ev, tv, onev)) *
         rat_poly_store_Z(&(ws->imag_beta), rat_hyperbola_param_imag_beta_val_Z(ev, tv, onev, twov)) *
         rat_poly_store_Z(&(ws->real_x), rat_hyperbola_param_real_x_val_Z(ev, tv, onev)) *
         rat_poly_store_Z(&(ws->imag_x), rat_hyperbola_param_imag_x_val_Z(ev, tv, onev, twov)) *
         rat_poly_store_Z(&(ws->x_shift), rat_hyperbola_param_x_shift_val_Z(ev, tv, onev, twov)) *
         rat_poly_store_Z(&(ws->real_y), rat_hyperbola_param_real_y_val_Z(ev, tv, onev)) *
         rat_poly_store_Z(&(ws->imag_y), rat_hyperbola_param_imag_y_val_Z(ev, tv, onev, twov)) *
         rat_poly_store_Z(&(ws->y_shift), rat_hyperbola_param_y_shift_val_Z(ev, tv, onev, twov)) *
         rat_poly_add_workspace_result_Z(
           &(ws->op_one_plus_t2),
           onev,
           rat_hyperbola_param_t2_val_Z(tv)) *
         rat_poly_sub_workspace_result_Z(
           &(ws->op_one_minus_t2),
           onev,
           rat_hyperbola_param_t2_val_Z(tv)) *
         rat_poly_sub_workspace_result_Z(
           &(ws->op_x_shift),
           rat_hyperbola_param_real_x_val_Z(ev, tv, onev),
           rat_hyperbola_param_imag_x_val_Z(ev, tv, onev, twov)) *
         rat_poly_add_workspace_result_Z(
           &(ws->op_out_x),
           rpt_x(rhv_center(ev)),
           rat_hyperbola_param_x_shift_val_Z(ev, tv, onev, twov)) *
         rat_poly_add_workspace_result_Z(
           &(ws->op_y_shift),
           rat_hyperbola_param_real_y_val_Z(ev, tv, onev),
           rat_hyperbola_param_imag_y_val_Z(ev, tv, onev, twov)) *
         rat_poly_store_Z(
           &(out->x),
           rat_poly_add_val_Z(
             rpt_x(rhv_center(ev)),
             rat_hyperbola_param_x_shift_val_Z(ev, tv, onev, twov))) *
         rat_poly_store_undef_Z(&(out->y)) *
         rat_poly_workspace_undef_Z(&(ws->op_out_y))
  */
  rat_poly_add(&(ws->op_out_y), &(out->y), &(e->center.y), &(ws->y_shift));
}

/*
 * The parameterization above misses the local point (-1, 0).
 * In global coordinates this is:
 *   center - real_scale * (dir_x, dir_y)
 */
void rat_hyperbola_missed_point(struct rat_hyperbola_missed_point_workspace *ws,
                              struct rat_point *out,
                              struct rat_hyperbola *e)
/*@ With ev
    Require rat_hyperbola_missed_point_guard_Z(ev) &&
            rat_hyperbola_store_Z(e, ev) *
            rat_point_store_undef_Z(out) *
            rat_hyperbola_missed_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_hyperbola_missed_point_spec_R(ev, rv) &&
             rat_hyperbola_store_Z(e, ev) *
             rat_point_store_Z(out, rv) *
             rat_hyperbola_missed_workspace_store_Z(ws, ev)
*/
{
  /* real block */
  rat_poly_mul(&(ws->real_x), &(e->real_scale), &(e->dir_x));
  rat_poly_mul(&(ws->real_y), &(e->real_scale), &(e->dir_y));
  /* output block: real_x/real_y are ready; only the point coordinates remain. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_missed_point_workspace*, ws@pre) *
        store(&out, struct rat_point*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        rat_hyperbola_missed_point_guard_Z(ev) &&
        rat_hyperbola_store_Z(e, ev) *
        rat_poly_store_Z(&(ws->real_x), rat_hyperbola_missed_real_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->real_y), rat_hyperbola_missed_real_y_val_Z(ev)) *
        rat_point_store_undef_Z(out) *
        rat_poly_workspace_undef_Z(&(ws->op_out_x)) *
        rat_poly_workspace_undef_Z(&(ws->op_out_y))
  */
  rat_poly_sub(&(ws->op_out_x), &(out->x), &(e->center.x), &(ws->real_x));
  /*@ Assert
        store(&ws, struct rat_hyperbola_missed_point_workspace*, ws@pre) *
        store(&out, struct rat_point*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        rat_hyperbola_missed_point_guard_Z(ev) &&
        rat_hyperbola_store_Z(e, ev) *
        rat_poly_store_Z(&(ws->real_x), rat_hyperbola_missed_real_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->real_y), rat_hyperbola_missed_real_y_val_Z(ev)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_out_x),
          rpt_x(rhv_center(ev)),
          rat_hyperbola_missed_real_x_val_Z(ev)) *
        rat_poly_store_Z(
          &(out->x),
          rat_poly_sub_val_Z(
            rpt_x(rhv_center(ev)),
            rat_hyperbola_missed_real_x_val_Z(ev))) *
        rat_poly_store_undef_Z(&(out->y)) *
        rat_poly_workspace_undef_Z(&(ws->op_out_y))
  */
  rat_poly_sub(&(ws->op_out_y), &(out->y), &(e->center.y), &(ws->real_y));
}

/*
 * Raw conic coefficients:
 *   A*x^2 + B*x*y + C*y^2 + D*x + E*y + F = 0
 *
 * for the hyperbola basis representation
 *   P = center + alpha * real_scale * (dir_x, dir_y)
 *             + beta  * imag_scale * (-dir_y, dir_x),
 *   alpha^2 - beta^2 = 1.
 */
void rat_hyperbola_conic_coeffs(struct rat_hyperbola_conic_coeffs_workspace *ws,
                              struct rat_conic *out,
                              struct rat_hyperbola *e,
                              struct rat_poly *two)
/*@ With ev twov
    Require rat_hyperbola_conic_coeffs_guard_Z(ev, twov) &&
            rat_hyperbola_store_Z(e, ev) *
            rat_poly_store_Z(two, twov) *
            rat_conic_store_undef_Z(out) *
            rat_hyperbola_conic_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_hyperbola_conic_coeffs_spec_R(ev, twov, rv) &&
             rat_hyperbola_conic_coeffs_result_Z(ws, out, e, two, ev, twov, rv)
 */
{
  /* pre block */
  rat_poly_square(&(ws->real2), &(e->real_scale));
  rat_poly_square(&(ws->imag2), &(e->imag_scale));
  rat_poly_square(&(ws->dir_x2), &(e->dir_x));
  rat_poly_square(&(ws->dir_y2), &(e->dir_y));
  rat_poly_mul(&(ws->dir_xy), &(e->dir_x), &(e->dir_y));
  rat_poly_add(&(ws->op_add_dir_norm), &(ws->dir_norm), &(ws->dir_x2), &(ws->dir_y2));
  rat_poly_square(&(ws->dir_norm2), &(ws->dir_norm));

  rat_poly_mul(&(ws->center_dot_x), &(e->dir_x), &(e->center.x));
  rat_poly_mul(&(ws->center_dot_y), &(e->dir_y), &(e->center.y));
  rat_poly_add(&(ws->op_add_center_dot), &(ws->center_dot), &(ws->center_dot_x), &(ws->center_dot_y));
  rat_poly_neg(&(ws->neg_center_dot), &(ws->center_dot));

  rat_poly_mul(&(ws->center_cross_x), &(e->dir_y), &(e->center.x));
  rat_poly_mul(&(ws->center_cross_y), &(e->dir_x), &(e->center.y));
  rat_poly_sub(&(ws->op_sub_center_cross), &(ws->center_cross), &(ws->center_cross_x), &(ws->center_cross_y));

  /* A block: pre block is ready; coefficient output is still fully undef. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_conic_coeffs_workspace*, ws@pre) *
        store(&out, struct rat_conic*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_conic_coeffs_guard_Z(ev, twov) &&
        rat_poly_store_Z(&(ws->center_cross_x), rat_hyperbola_center_cross_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_y), rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross), rat_hyperbola_center_cross_val_Z(ev)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_sub_center_cross),
          rat_hyperbola_center_cross_x_val_Z(ev),
          rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
        rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
        rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
        rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
        rat_poly_store_Z(&(ws->center_dot), rat_hyperbola_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->neg_center_dot), rat_hyperbola_neg_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_x), rat_hyperbola_center_dot_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_y), rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_center_dot),
          rat_hyperbola_center_dot_x_val_Z(ev),
          rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm), rat_hyperbola_dir_norm_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm2), rat_hyperbola_dir_norm2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_x2), rat_hyperbola_dir_x2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_y2), rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_dir_norm),
          rat_hyperbola_dir_x2_val_Z(ev),
          rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_xy), rat_hyperbola_dir_xy_val_Z(ev)) *
        rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
        rat_poly_store_Z(&(ws->imag2), rat_hyperbola_imag2_val_Z(ev)) *
        rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev)) *
        rat_poly_store_Z(&(ws->real2), rat_hyperbola_real2_val_Z(ev)) *

        rat_poly_workspace_undef_Z(&(ws->op_raw_f)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_f_left)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_e)) *
        rat_poly_workspace_undef_Z(&(ws->op_d_right_two)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_c)) *
        rat_poly_workspace_undef_Z(&(ws->op_sub_raw_b_base)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_a)) *
        rat_poly_store_undef_Z(&(ws->raw_f_tail)) *
        rat_poly_store_undef_Z(&(ws->raw_f_scale)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left2)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left1)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_d_right_core)) *
        rat_poly_store_undef_Z(&(ws->raw_d_right_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left_core)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_c_right)) *
        rat_poly_store_undef_Z(&(ws->raw_c_left)) *
        rat_poly_store_undef_Z(&(ws->tmp4)) *
        rat_poly_store_undef_Z(&(ws->tmp3)) *
        rat_poly_store_undef_Z(&(ws->tmp2)) *
        rat_poly_store_undef_Z(&(ws->tmp1)) *
        rat_poly_store_undef_Z(&(ws->center_cross2)) *
        rat_poly_store_undef_Z(&(ws->neg_center_dot2)) *
        rat_poly_store_Z(two, twov) *
        rat_conic_store_undef_Z(out)
  */
  rat_poly_mul(&(ws->tmp1), &(ws->imag2), &(ws->dir_x2));
  rat_poly_mul(&(ws->tmp2), &(ws->real2), &(ws->dir_y2));
  rat_poly_sub(&(ws->op_add_raw_a), &(out->A), &(ws->tmp1), &(ws->tmp2));

  /* B block: A is done; B is the next coefficient to materialize. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_conic_coeffs_workspace*, ws@pre) *
        store(&out, struct rat_conic*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_conic_coeffs_guard_Z(ev, twov) &&
        rat_poly_store_Z(
          &(ws->tmp1),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->tmp2),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->A),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_a),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_undef_Z(&(out->F)) *
        rat_poly_store_undef_Z(&(out->E)) *
        rat_poly_store_undef_Z(&(out->D)) *
        rat_poly_store_undef_Z(&(out->C)) *
        rat_poly_store_undef_Z(&(out->B)) *
        rat_poly_store_Z(&(ws->real2), rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_y2), rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->imag2), rat_hyperbola_imag2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_x2), rat_hyperbola_dir_x2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_x), rat_hyperbola_center_cross_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_y), rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross), rat_hyperbola_center_cross_val_Z(ev)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_sub_center_cross),
          rat_hyperbola_center_cross_x_val_Z(ev),
          rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
        rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
        rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
        rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
        rat_poly_store_Z(&(ws->center_dot), rat_hyperbola_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->neg_center_dot), rat_hyperbola_neg_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_x), rat_hyperbola_center_dot_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_y), rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_center_dot),
          rat_hyperbola_center_dot_x_val_Z(ev),
          rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm), rat_hyperbola_dir_norm_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm2), rat_hyperbola_dir_norm2_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_dir_norm),
          rat_hyperbola_dir_x2_val_Z(ev),
          rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_xy), rat_hyperbola_dir_xy_val_Z(ev)) *
        rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
        rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev)) *
        rat_poly_workspace_undef_Z(&(ws->op_raw_f)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_f_left)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_e)) *
        rat_poly_workspace_undef_Z(&(ws->op_d_right_two)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_c)) *
        rat_poly_workspace_undef_Z(&(ws->op_sub_raw_b_base)) *
        rat_poly_store_undef_Z(&(ws->raw_f_tail)) *
        rat_poly_store_undef_Z(&(ws->raw_f_scale)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left2)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left1)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_d_right_core)) *
        rat_poly_store_undef_Z(&(ws->raw_d_right_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left_core)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_c_right)) *
        rat_poly_store_undef_Z(&(ws->raw_c_left)) *
        rat_poly_store_undef_Z(&(ws->tmp4)) *
        rat_poly_store_undef_Z(&(ws->tmp3)) *
        rat_poly_store_undef_Z(&(ws->center_cross2)) *
        rat_poly_store_undef_Z(&(ws->neg_center_dot2)) *
        rat_poly_store_Z(two, twov)
  */
  rat_poly_add(&(ws->op_sub_raw_b_base), &(ws->tmp3), &(ws->imag2), &(ws->real2));
  rat_poly_mul(&(ws->tmp4), &(ws->tmp3), &(ws->dir_xy));
  rat_poly_mul(&(out->B), &(ws->tmp4), two);

  /* C block: A and B are fixed; C is still undef. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_conic_coeffs_workspace*, ws@pre) *
        store(&out, struct rat_conic*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_conic_coeffs_guard_Z(ev, twov) &&
        rat_poly_store_Z(&(ws->tmp4), rat_hyperbola_raw_b_scaled_val_Z(ev)) *
        rat_poly_store_Z(two, twov) *
        rat_poly_store_Z(&(out->B), rat_hyperbola_raw_B_val_Z(ev, twov)) *
        rat_poly_store_Z(&(ws->tmp3), rat_hyperbola_raw_b_base_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_xy), rat_hyperbola_dir_xy_val_Z(ev)) *
        rat_poly_store_Z(&(ws->imag2), rat_hyperbola_imag2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->real2), rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_sub_raw_b_base),
          rat_hyperbola_imag2_val_Z(ev),
          rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->tmp1),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->tmp2),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->A),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_a),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_undef_Z(&(out->F)) *
        rat_poly_store_undef_Z(&(out->E)) *
        rat_poly_store_undef_Z(&(out->D)) *
        rat_poly_store_undef_Z(&(out->C)) *
        rat_poly_store_Z(&(ws->dir_y2), rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_x2), rat_hyperbola_dir_x2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_x), rat_hyperbola_center_cross_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_y), rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross), rat_hyperbola_center_cross_val_Z(ev)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_sub_center_cross),
          rat_hyperbola_center_cross_x_val_Z(ev),
          rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
        rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
        rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
        rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
        rat_poly_store_Z(&(ws->center_dot), rat_hyperbola_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->neg_center_dot), rat_hyperbola_neg_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_x), rat_hyperbola_center_dot_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_y), rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_center_dot),
          rat_hyperbola_center_dot_x_val_Z(ev),
          rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm), rat_hyperbola_dir_norm_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm2), rat_hyperbola_dir_norm2_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_dir_norm),
          rat_hyperbola_dir_x2_val_Z(ev),
          rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
        rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev)) *
        rat_poly_workspace_undef_Z(&(ws->op_raw_f)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_f_left)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_e)) *
        rat_poly_workspace_undef_Z(&(ws->op_d_right_two)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_c)) *
        rat_poly_store_undef_Z(&(ws->raw_f_tail)) *
        rat_poly_store_undef_Z(&(ws->raw_f_scale)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left2)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left1)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_d_right_core)) *
        rat_poly_store_undef_Z(&(ws->raw_d_right_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left_core)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_c_right)) *
        rat_poly_store_undef_Z(&(ws->raw_c_left)) *
        rat_poly_store_undef_Z(&(ws->center_cross2)) *
        rat_poly_store_undef_Z(&(ws->neg_center_dot2))
  */
  rat_poly_mul(&(ws->raw_c_left), &(ws->imag2), &(ws->dir_y2));
  rat_poly_mul(&(ws->raw_c_right), &(ws->real2), &(ws->dir_x2));
  rat_poly_sub(&(ws->op_add_raw_c), &(out->C), &(ws->raw_c_left), &(ws->raw_c_right));

  /* D block: A/B/C are stable; D remains the first nontrivial subtraction chain. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_conic_coeffs_workspace*, ws@pre) *
        store(&out, struct rat_conic*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_conic_coeffs_guard_Z(ev, twov) &&
        rat_poly_store_Z(
          &(ws->raw_c_left),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_c_right),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->C),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_c),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(&(ws->real2), rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_x2), rat_hyperbola_dir_x2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->imag2), rat_hyperbola_imag2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_y2), rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->tmp4), rat_hyperbola_raw_b_scaled_val_Z(ev)) *
        rat_poly_store_Z(two, twov) *
        rat_poly_store_Z(&(out->B), rat_hyperbola_raw_B_val_Z(ev, twov)) *
        rat_poly_store_Z(&(ws->tmp3), rat_hyperbola_raw_b_base_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_xy), rat_hyperbola_dir_xy_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_sub_raw_b_base),
          rat_hyperbola_imag2_val_Z(ev),
          rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->tmp1),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->tmp2),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->A),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_a),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_undef_Z(&(out->F)) *
        rat_poly_store_undef_Z(&(out->E)) *
        rat_poly_store_undef_Z(&(out->D)) *
        rat_poly_store_Z(&(ws->center_cross_x), rat_hyperbola_center_cross_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_y), rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross), rat_hyperbola_center_cross_val_Z(ev)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_sub_center_cross),
          rat_hyperbola_center_cross_x_val_Z(ev),
          rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
        rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
        rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
        rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
        rat_poly_store_Z(&(ws->center_dot), rat_hyperbola_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->neg_center_dot), rat_hyperbola_neg_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_x), rat_hyperbola_center_dot_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_y), rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_center_dot),
          rat_hyperbola_center_dot_x_val_Z(ev),
          rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm), rat_hyperbola_dir_norm_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm2), rat_hyperbola_dir_norm2_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_dir_norm),
          rat_hyperbola_dir_x2_val_Z(ev),
          rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
        rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev)) *
        rat_poly_workspace_undef_Z(&(ws->op_raw_f)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_f_left)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_e)) *
        rat_poly_workspace_undef_Z(&(ws->op_d_right_two)) *
        rat_poly_store_undef_Z(&(ws->raw_f_tail)) *
        rat_poly_store_undef_Z(&(ws->raw_f_scale)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left2)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left1)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_d_right_core)) *
        rat_poly_store_undef_Z(&(ws->raw_d_right_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left_core)) *
        rat_poly_store_undef_Z(&(ws->raw_d_left_seed)) *
        rat_poly_store_undef_Z(&(ws->center_cross2)) *
        rat_poly_store_undef_Z(&(ws->neg_center_dot2))
  */
  rat_poly_mul(&(ws->raw_d_left_seed), &(ws->imag2), &(e->dir_x));
  rat_poly_mul(&(ws->raw_d_left_core), &(ws->raw_d_left_seed), &(ws->neg_center_dot));
  rat_poly_mul(&(ws->raw_d_right_seed), &(ws->real2), &(e->dir_y));
  rat_poly_mul(&(ws->raw_d_right_core), &(ws->raw_d_right_seed), &(ws->center_cross));
  rat_poly_add(&(ws->op_d_right_two), &(ws->raw_d_left), &(ws->raw_d_left_core), &(ws->raw_d_right_core));
  rat_poly_mul(&(out->D), &(ws->raw_d_left), two);

  /* E block: D is finished; E uses the hyperbola subtraction form. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_conic_coeffs_workspace*, ws@pre) *
        store(&out, struct rat_conic*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_conic_coeffs_guard_Z(ev, twov) &&
        rat_poly_store_Z(
          &(ws->raw_d_left),
          rat_poly_add_val_Z(
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
              rat_hyperbola_neg_center_dot_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
              rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(two, twov) *
        rat_poly_store_Z(
          &(out->D),
          rat_poly_mul_val_Z(
            rat_poly_add_val_Z(
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
                rat_hyperbola_neg_center_dot_val_Z(ev)),
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
                rat_hyperbola_center_cross_val_Z(ev))),
            twov)) *
        rat_poly_store_Z(
          &(ws->raw_d_left_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_right_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_d_right_two),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_right_seed),
          rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev))) *
        rat_poly_store_Z(&(ws->center_cross), rat_hyperbola_center_cross_val_Z(ev)) *
        rat_poly_store_Z(&(ws->real2), rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
        rat_poly_store_Z(
          &(ws->raw_d_left_seed),
          rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev))) *
        rat_poly_store_Z(&(ws->neg_center_dot), rat_hyperbola_neg_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->imag2), rat_hyperbola_imag2_val_Z(ev)) *
        rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
        rat_poly_store_Z(
          &(ws->raw_c_left),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_c_right),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->C),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_c),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(&(ws->dir_x2), rat_hyperbola_dir_x2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_y2), rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->tmp4), rat_hyperbola_raw_b_scaled_val_Z(ev)) *
        rat_poly_store_Z(&(out->B), rat_hyperbola_raw_B_val_Z(ev, twov)) *
        rat_poly_store_Z(&(ws->tmp3), rat_hyperbola_raw_b_base_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_xy), rat_hyperbola_dir_xy_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_sub_raw_b_base),
          rat_hyperbola_imag2_val_Z(ev),
          rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->tmp1),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->tmp2),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->A),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_a),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_undef_Z(&(out->F)) *
        rat_poly_store_undef_Z(&(out->E)) *
        rat_poly_store_Z(&(ws->center_cross_x), rat_hyperbola_center_cross_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_y), rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_sub_center_cross),
          rat_hyperbola_center_cross_x_val_Z(ev),
          rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
        rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
        rat_poly_store_Z(&(ws->center_dot), rat_hyperbola_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_x), rat_hyperbola_center_dot_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_y), rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_center_dot),
          rat_hyperbola_center_dot_x_val_Z(ev),
          rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm), rat_hyperbola_dir_norm_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm2), rat_hyperbola_dir_norm2_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_dir_norm),
          rat_hyperbola_dir_x2_val_Z(ev),
          rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
        rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev)) *
        rat_poly_workspace_undef_Z(&(ws->op_raw_f)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_f_left)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_e)) *
        rat_poly_store_undef_Z(&(ws->raw_f_tail)) *
        rat_poly_store_undef_Z(&(ws->raw_f_scale)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left2)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left1)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_right_seed)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_core)) *
        rat_poly_store_undef_Z(&(ws->raw_e_left_seed)) *
        rat_poly_store_undef_Z(&(ws->center_cross2)) *
        rat_poly_store_undef_Z(&(ws->neg_center_dot2))
  */
  rat_poly_mul(&(ws->raw_e_left_seed), &(ws->imag2), &(e->dir_y));
  rat_poly_mul(&(ws->raw_e_left_core), &(ws->raw_e_left_seed), &(ws->neg_center_dot));
  rat_poly_mul(&(ws->raw_e_right_seed), &(ws->real2), &(e->dir_x));
  rat_poly_mul(&(ws->raw_e_right_core), &(ws->raw_e_right_seed), &(ws->center_cross));
  rat_poly_sub(&(ws->op_add_raw_e), &(ws->raw_e_left), &(ws->raw_e_left_core), &(ws->raw_e_right_core));
  rat_poly_mul(&(out->E), &(ws->raw_e_left), two);

  /* F block: A-E are fixed; F is the last mid_mid subtraction chain. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_conic_coeffs_workspace*, ws@pre) *
        store(&out, struct rat_conic*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_conic_coeffs_guard_Z(ev, twov) &&
        rat_poly_store_Z(
          &(ws->raw_e_left),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
              rat_hyperbola_neg_center_dot_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
              rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(two, twov) *
        rat_poly_store_Z(
          &(out->E),
          rat_poly_mul_val_Z(
            rat_poly_sub_val_Z(
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
                rat_hyperbola_neg_center_dot_val_Z(ev)),
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
                rat_hyperbola_center_cross_val_Z(ev))),
            twov)) *
        rat_poly_store_Z(
          &(ws->raw_e_left_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_e_right_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_e),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_e_right_seed),
          rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev))) *
        rat_poly_store_Z(&(ws->center_cross), rat_hyperbola_center_cross_val_Z(ev)) *
        rat_poly_store_Z(&(ws->real2), rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
        rat_poly_store_Z(
          &(ws->raw_e_left_seed),
          rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev))) *
        rat_poly_store_Z(&(ws->neg_center_dot), rat_hyperbola_neg_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->imag2), rat_hyperbola_imag2_val_Z(ev)) *
        rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
        rat_poly_store_Z(
          &(ws->raw_d_left),
          rat_poly_add_val_Z(
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
              rat_hyperbola_neg_center_dot_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
              rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(
          &(out->D),
          rat_poly_mul_val_Z(
            rat_poly_add_val_Z(
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
                rat_hyperbola_neg_center_dot_val_Z(ev)),
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
                rat_hyperbola_center_cross_val_Z(ev))),
            twov)) *
        rat_poly_store_Z(
          &(ws->raw_d_left_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_right_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_d_right_two),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_right_seed),
          rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_left_seed),
          rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev))) *
        rat_poly_store_Z(
          &(ws->raw_c_left),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_c_right),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->C),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_c),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(&(ws->dir_x2), rat_hyperbola_dir_x2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_y2), rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->tmp4), rat_hyperbola_raw_b_scaled_val_Z(ev)) *
        rat_poly_store_Z(&(out->B), rat_hyperbola_raw_B_val_Z(ev, twov)) *
        rat_poly_store_Z(&(ws->tmp3), rat_hyperbola_raw_b_base_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_xy), rat_hyperbola_dir_xy_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_sub_raw_b_base),
          rat_hyperbola_imag2_val_Z(ev),
          rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->tmp1),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->tmp2),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->A),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_a),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_undef_Z(&(out->F)) *
        rat_poly_store_Z(&(ws->center_cross_x), rat_hyperbola_center_cross_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_y), rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_sub_center_cross),
          rat_hyperbola_center_cross_x_val_Z(ev),
          rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
        rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
        rat_poly_store_Z(&(ws->center_dot), rat_hyperbola_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_x), rat_hyperbola_center_dot_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_y), rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_center_dot),
          rat_hyperbola_center_dot_x_val_Z(ev),
          rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm), rat_hyperbola_dir_norm_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm2), rat_hyperbola_dir_norm2_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_dir_norm),
          rat_hyperbola_dir_x2_val_Z(ev),
          rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
        rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev)) *
        rat_poly_workspace_undef_Z(&(ws->op_raw_f)) *
        rat_poly_workspace_undef_Z(&(ws->op_add_raw_f_left)) *
        rat_poly_store_undef_Z(&(ws->raw_f_tail)) *
        rat_poly_store_undef_Z(&(ws->raw_f_scale)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left2)) *
        rat_poly_store_undef_Z(&(ws->raw_f_left1)) *
        rat_poly_store_undef_Z(&(ws->center_cross2)) *
        rat_poly_store_undef_Z(&(ws->neg_center_dot2))
  */
  /* F basis block: build reusable squared operands */
  rat_poly_square(&(ws->neg_center_dot2), &(ws->neg_center_dot));
  rat_poly_square(&(ws->center_cross2), &(ws->center_cross));
  /* F left chain: raw_f_left = imag2 * neg_center_dot2 - real2 * center_cross2 */
  rat_poly_mul(&(ws->raw_f_left1), &(ws->imag2), &(ws->neg_center_dot2));
  rat_poly_mul(&(ws->raw_f_left2), &(ws->real2), &(ws->center_cross2));
  rat_poly_sub(&(ws->op_add_raw_f_left), &(ws->raw_f_left), &(ws->raw_f_left1), &(ws->raw_f_left2));
  /* F tail chain: raw_f_tail = (real2 * imag2) * dir_norm2 */
  rat_poly_mul(&(ws->raw_f_scale), &(ws->real2), &(ws->imag2));
  rat_poly_mul(&(ws->raw_f_tail), &(ws->raw_f_scale), &(ws->dir_norm2));
  /* F final merge: out->F = raw_f_left - raw_f_tail */
  /*@ Assert
        store(&ws, struct rat_hyperbola_conic_coeffs_workspace*, ws@pre) *
        store(&out, struct rat_conic*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_conic_coeffs_guard_Z(ev, twov) &&
        rat_poly_store_Z(
          &(ws->raw_f_scale),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_imag2_val_Z(ev))) *
        rat_poly_store_Z(&(ws->dir_norm2), rat_hyperbola_dir_norm2_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->raw_f_tail),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_imag2_val_Z(ev)),
            rat_hyperbola_dir_norm2_val_Z(ev))) *
        rat_poly_store_Z(&(ws->real2), rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->imag2), rat_hyperbola_imag2_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->raw_f_left1),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev)))) *
        rat_poly_store_Z(
          &(ws->raw_f_left2),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(
          &(ws->raw_f_left),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev))),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev))))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_f_left),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev))),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(
          &(ws->center_cross2),
          rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->neg_center_dot2),
          rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev))) *
        rat_poly_store_Z(&(ws->center_cross), rat_hyperbola_center_cross_val_Z(ev)) *
        rat_poly_store_Z(&(ws->neg_center_dot), rat_hyperbola_neg_center_dot_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->raw_e_left),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
              rat_hyperbola_neg_center_dot_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
              rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(two, twov) *
        rat_poly_store_Z(
          &(out->E),
          rat_poly_mul_val_Z(
            rat_poly_sub_val_Z(
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
                rat_hyperbola_neg_center_dot_val_Z(ev)),
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
                rat_hyperbola_center_cross_val_Z(ev))),
            twov)) *
        rat_poly_store_Z(
          &(ws->raw_e_left_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_e_right_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_e),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_e_right_seed),
          rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev))) *
        rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
        rat_poly_store_Z(
          &(ws->raw_e_left_seed),
          rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev))) *
        rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
        rat_poly_store_Z(
          &(ws->raw_d_left),
          rat_poly_add_val_Z(
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
              rat_hyperbola_neg_center_dot_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
              rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(
          &(out->D),
          rat_poly_mul_val_Z(
            rat_poly_add_val_Z(
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
                rat_hyperbola_neg_center_dot_val_Z(ev)),
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
                rat_hyperbola_center_cross_val_Z(ev))),
            twov)) *
        rat_poly_store_Z(
          &(ws->raw_d_left_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_right_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_d_right_two),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_right_seed),
          rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_left_seed),
          rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev))) *
        rat_poly_store_Z(
          &(ws->raw_c_left),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_c_right),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->C),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_c),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(&(ws->dir_x2), rat_hyperbola_dir_x2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_y2), rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->tmp4), rat_hyperbola_raw_b_scaled_val_Z(ev)) *
        rat_poly_store_Z(&(out->B), rat_hyperbola_raw_B_val_Z(ev, twov)) *
        rat_poly_store_Z(&(ws->tmp3), rat_hyperbola_raw_b_base_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_xy), rat_hyperbola_dir_xy_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_sub_raw_b_base),
          rat_hyperbola_imag2_val_Z(ev),
          rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->tmp1),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->tmp2),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->A),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_a),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_undef_Z(&(out->F)) *
        rat_poly_store_Z(&(ws->center_cross_x), rat_hyperbola_center_cross_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_y), rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_sub_center_cross),
          rat_hyperbola_center_cross_x_val_Z(ev),
          rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
        rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
        rat_poly_store_Z(&(ws->center_dot), rat_hyperbola_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_x), rat_hyperbola_center_dot_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_y), rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_center_dot),
          rat_hyperbola_center_dot_x_val_Z(ev),
          rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm), rat_hyperbola_dir_norm_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_dir_norm),
          rat_hyperbola_dir_x2_val_Z(ev),
          rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
        rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev)) *
        rat_poly_workspace_undef_Z(&(ws->op_raw_f))
  */
  rat_poly_sub(&(ws->op_raw_f), &(out->F), &(ws->raw_f_left), &(ws->raw_f_tail));
  /* result block: all six coefficients are materialized, and the workspace is fully defined. */
  /*@ Assert
        store(&ws, struct rat_hyperbola_conic_coeffs_workspace*, ws@pre) *
        store(&out, struct rat_conic*, out@pre) *
        store(&e, struct rat_hyperbola*, e@pre) *
        store(&two, struct rat_poly*, two@pre) *
        rat_hyperbola_conic_coeffs_guard_Z(ev, twov) &&
        rat_poly_store_Z(
          &(ws->raw_f_left),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev))),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev))))) *
        rat_poly_store_Z(
          &(ws->raw_f_tail),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_imag2_val_Z(ev)),
            rat_hyperbola_dir_norm2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->F),
          rat_poly_sub_val_Z(
            rat_poly_sub_val_Z(
              rat_poly_mul_val_Z(
                rat_hyperbola_imag2_val_Z(ev),
                rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev))),
              rat_poly_mul_val_Z(
                rat_hyperbola_real2_val_Z(ev),
                rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev)))),
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(
                rat_hyperbola_real2_val_Z(ev),
                rat_hyperbola_imag2_val_Z(ev)),
              rat_hyperbola_dir_norm2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_raw_f),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev))),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev)))),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_imag2_val_Z(ev)),
            rat_hyperbola_dir_norm2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_f_scale),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_imag2_val_Z(ev))) *
        rat_poly_store_Z(&(ws->dir_norm2), rat_hyperbola_dir_norm2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->real2), rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->imag2), rat_hyperbola_imag2_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->raw_f_left1),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev)))) *
        rat_poly_store_Z(
          &(ws->raw_f_left2),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_f_left),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev))),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(
          &(ws->center_cross2),
          rat_poly_square_val_Z(rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->neg_center_dot2),
          rat_poly_square_val_Z(rat_hyperbola_neg_center_dot_val_Z(ev))) *
        rat_poly_store_Z(&(ws->center_cross), rat_hyperbola_center_cross_val_Z(ev)) *
        rat_poly_store_Z(&(ws->neg_center_dot), rat_hyperbola_neg_center_dot_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->raw_e_left),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
              rat_hyperbola_neg_center_dot_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
              rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(two, twov) *
        rat_poly_store_Z(
          &(out->E),
          rat_poly_mul_val_Z(
            rat_poly_sub_val_Z(
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
                rat_hyperbola_neg_center_dot_val_Z(ev)),
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
                rat_hyperbola_center_cross_val_Z(ev))),
            twov)) *
        rat_poly_store_Z(
          &(ws->raw_e_left_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_e_right_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_e),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_e_right_seed),
          rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_x(ev))) *
        rat_poly_store_Z(&(e->dir_x), rhv_dir_x(ev)) *
        rat_poly_store_Z(
          &(ws->raw_e_left_seed),
          rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_y(ev))) *
        rat_poly_store_Z(&(e->dir_y), rhv_dir_y(ev)) *
        rat_poly_store_Z(
          &(ws->raw_d_left),
          rat_poly_add_val_Z(
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
              rat_hyperbola_neg_center_dot_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
              rat_hyperbola_center_cross_val_Z(ev)))) *
        rat_poly_store_Z(
          &(out->D),
          rat_poly_mul_val_Z(
            rat_poly_add_val_Z(
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
                rat_hyperbola_neg_center_dot_val_Z(ev)),
              rat_poly_mul_val_Z(
                rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
                rat_hyperbola_center_cross_val_Z(ev))),
            twov)) *
        rat_poly_store_Z(
          &(ws->raw_d_left_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_right_core),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_d_right_two),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev)),
            rat_hyperbola_neg_center_dot_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev)),
            rat_hyperbola_center_cross_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_right_seed),
          rat_poly_mul_val_Z(rat_hyperbola_real2_val_Z(ev), rhv_dir_y(ev))) *
        rat_poly_store_Z(
          &(ws->raw_d_left_seed),
          rat_poly_mul_val_Z(rat_hyperbola_imag2_val_Z(ev), rhv_dir_x(ev))) *
        rat_poly_store_Z(
          &(ws->raw_c_left),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->raw_c_right),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->C),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_c),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(&(ws->dir_x2), rat_hyperbola_dir_x2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_y2), rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(ws->tmp4), rat_hyperbola_raw_b_scaled_val_Z(ev)) *
        rat_poly_store_Z(&(out->B), rat_hyperbola_raw_B_val_Z(ev, twov)) *
        rat_poly_store_Z(&(ws->tmp3), rat_hyperbola_raw_b_base_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_xy), rat_hyperbola_dir_xy_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_sub_raw_b_base),
          rat_hyperbola_imag2_val_Z(ev),
          rat_hyperbola_real2_val_Z(ev)) *
        rat_poly_store_Z(
          &(ws->tmp1),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev))) *
        rat_poly_store_Z(
          &(ws->tmp2),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(
          &(out->A),
          rat_poly_sub_val_Z(
            rat_poly_mul_val_Z(
              rat_hyperbola_imag2_val_Z(ev),
              rat_hyperbola_dir_x2_val_Z(ev)),
            rat_poly_mul_val_Z(
              rat_hyperbola_real2_val_Z(ev),
              rat_hyperbola_dir_y2_val_Z(ev)))) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_add_raw_a),
          rat_poly_mul_val_Z(
            rat_hyperbola_imag2_val_Z(ev),
            rat_hyperbola_dir_x2_val_Z(ev)),
          rat_poly_mul_val_Z(
            rat_hyperbola_real2_val_Z(ev),
            rat_hyperbola_dir_y2_val_Z(ev))) *
        rat_poly_store_Z(&(ws->center_cross_x), rat_hyperbola_center_cross_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_cross_y), rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_sub_workspace_result_Z(
          &(ws->op_sub_center_cross),
          rat_hyperbola_center_cross_x_val_Z(ev),
          rat_hyperbola_center_cross_y_val_Z(ev)) *
        rat_poly_store_Z(&(e->center.y), rpt_y(rhv_center(ev))) *
        rat_poly_store_Z(&(e->center.x), rpt_x(rhv_center(ev))) *
        rat_poly_store_Z(&(ws->center_dot), rat_hyperbola_center_dot_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_x), rat_hyperbola_center_dot_x_val_Z(ev)) *
        rat_poly_store_Z(&(ws->center_dot_y), rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_center_dot),
          rat_hyperbola_center_dot_x_val_Z(ev),
          rat_hyperbola_center_dot_y_val_Z(ev)) *
        rat_poly_store_Z(&(ws->dir_norm), rat_hyperbola_dir_norm_val_Z(ev)) *
        rat_poly_add_workspace_result_Z(
          &(ws->op_add_dir_norm),
          rat_hyperbola_dir_x2_val_Z(ev),
          rat_hyperbola_dir_y2_val_Z(ev)) *
        rat_poly_store_Z(&(e->imag_scale), rhv_imag_scale(ev)) *
        rat_poly_store_Z(&(e->real_scale), rhv_real_scale(ev))
  */
}
