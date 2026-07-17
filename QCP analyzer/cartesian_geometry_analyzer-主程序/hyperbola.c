#include "int_array_def.h"
#include "rat_geo_def.h"
#include "rat_poly_ops.h"

/*
 * Hyperbola model:
 *
 *   U = real_scale * (dir_x, dir_y)
 *   V = imag_scale * (-dir_y, dir_x)
 *   P = center + alpha U + beta V
 *   alpha^2 - beta^2 = 1
 *
 * Rational single-parameter form:
 *
 *   alpha = (1 + t^2) / (1 - t^2)
 *   beta  = 2t / (1 - t^2)
 *
 * The parameter values satisfying 1 - t^2 = 0 are excluded.  The caller
 * supplies constant rational polynomials one=1 and two=2 because this library
 * does not allocate coefficient buffers.
 */

struct rat_hyperbola rat_hyperbola_make(struct rat_point center,
                                        struct rat_poly real_scale,
                                        struct rat_poly imag_scale,
                                        struct rat_poly dir_x,
                                        struct rat_poly dir_y)
{
  struct rat_hyperbola h;
  h.center = center;
  h.real_scale = real_scale;
  h.imag_scale = imag_scale;
  h.dir_x = dir_x;
  h.dir_y = dir_y;
  return h;
}

struct rat_point rat_hyperbola_param_point(struct rat_hyperbola_param_workspace *ws,
                                           struct rat_hyperbola *h,
                                           struct rat_poly *t,
                                           struct rat_poly *one,
                                           struct rat_poly *two)
{
  poly_frac_mul(&(ws->t2), t, t);
  poly_frac_add(&(ws->one_plus_t2), ws->sub_tmp1, ws->sub_tmp2, one, &(ws->t2));
  poly_frac_sub(&(ws->one_minus_t2), ws->sub_tmp1, ws->sub_tmp2, one, &(ws->t2));

  poly_frac_mul(&(ws->two_t), two, t);
  poly_frac_div(&(ws->alpha), &(ws->one_plus_t2), &(ws->one_minus_t2));
  poly_frac_div(&(ws->beta), &(ws->two_t), &(ws->one_minus_t2));

  poly_frac_mul(&(ws->real_alpha), &(ws->alpha), &(h->real_scale));
  poly_frac_mul(&(ws->imag_beta), &(ws->beta), &(h->imag_scale));

  poly_frac_mul(&(ws->real_x), &(ws->real_alpha), &(h->dir_x));
  poly_frac_mul(&(ws->imag_x), &(ws->imag_beta), &(h->dir_y));
  poly_frac_sub(&(ws->x_shift), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->real_x), &(ws->imag_x));
  poly_frac_add(&(ws->out.x), ws->sub_tmp1, ws->sub_tmp2,
                &(h->center.x), &(ws->x_shift));

  poly_frac_mul(&(ws->real_y), &(ws->real_alpha), &(h->dir_y));
  poly_frac_mul(&(ws->imag_y), &(ws->imag_beta), &(h->dir_x));
  poly_frac_add(&(ws->y_shift), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->real_y), &(ws->imag_y));
  poly_frac_add(&(ws->out.y), ws->sub_tmp1, ws->sub_tmp2,
                &(h->center.y), &(ws->y_shift));

  return ws->out;
}

struct rat_point rat_hyperbola_param_pair(struct rat_hyperbola_param_workspace *ws,
                                          struct rat_hyperbola *h,
                                          struct rat_poly *t,
                                          struct rat_poly *one,
                                          struct rat_poly *two)
{
  return rat_hyperbola_param_point(ws, h, t, one, two);
}

struct rat_point rat_hyperbola_missed_point(struct rat_center_conic_missed_point_workspace *ws,
                                            struct rat_hyperbola *h,
                                            struct rat_poly *zero)
{
  poly_frac_mul(&(ws->real_x), &(h->real_scale), &(h->dir_x));
  poly_frac_mul(&(ws->real_y), &(h->real_scale), &(h->dir_y));
  poly_frac_sub(&(ws->out.x), ws->sub_tmp1, ws->sub_tmp2,
                &(h->center.x), &(ws->real_x));
  poly_frac_sub(&(ws->out.y), ws->sub_tmp1, ws->sub_tmp2,
                &(h->center.y), &(ws->real_y));
  return ws->out;
}

struct rat_conic rat_conic_normalize(struct rat_conic_normalize_workspace *ws,
                                     struct rat_conic *raw)
{
  if (!rat_poly_is_zero(&(raw->A))) {
    poly_frac_div(&(ws->out.A), &(raw->A), &(raw->A));
    poly_frac_div(&(ws->out.B), &(raw->B), &(raw->A));
    poly_frac_div(&(ws->out.C), &(raw->C), &(raw->A));
    poly_frac_div(&(ws->out.D), &(raw->D), &(raw->A));
    poly_frac_div(&(ws->out.E), &(raw->E), &(raw->A));
    poly_frac_div(&(ws->out.F), &(raw->F), &(raw->A));
  } else if (!rat_poly_is_zero(&(raw->B))) {
    poly_frac_div(&(ws->out.A), &(raw->A), &(raw->B));
    poly_frac_div(&(ws->out.B), &(raw->B), &(raw->B));
    poly_frac_div(&(ws->out.C), &(raw->C), &(raw->B));
    poly_frac_div(&(ws->out.D), &(raw->D), &(raw->B));
    poly_frac_div(&(ws->out.E), &(raw->E), &(raw->B));
    poly_frac_div(&(ws->out.F), &(raw->F), &(raw->B));
  } else {
    poly_frac_div(&(ws->out.A), &(raw->A), &(raw->C));
    poly_frac_div(&(ws->out.B), &(raw->B), &(raw->C));
    poly_frac_div(&(ws->out.C), &(raw->C), &(raw->C));
    poly_frac_div(&(ws->out.D), &(raw->D), &(raw->C));
    poly_frac_div(&(ws->out.E), &(raw->E), &(raw->C));
    poly_frac_div(&(ws->out.F), &(raw->F), &(raw->C));
  }
  return ws->out;
}

struct rat_conic rat_hyperbola_conic_raw(struct rat_hyperbola_conic_workspace *ws,
                                         struct rat_hyperbola *h,
                                         struct rat_poly *zero,
                                         struct rat_poly *two)
{
  /*
   * Let q=(x-cx,y-cy), r=real_scale, s=imag_scale,
   * dx=dir_x, dy=dir_y.
   *
   * L1 = dx*(x-cx) + dy*(y-cy)
   * L2 = dx*(y-cy) - dy*(x-cx)
   *
   * The raw equation is:
   *   s^2*L1^2 - r^2*L2^2 - r^2*s^2*(dx^2+dy^2)^2 = 0.
   */
  poly_frac_mul(&(ws->real2), &(h->real_scale), &(h->real_scale));
  poly_frac_mul(&(ws->imag2), &(h->imag_scale), &(h->imag_scale));
  poly_frac_mul(&(ws->dir_x2), &(h->dir_x), &(h->dir_x));
  poly_frac_mul(&(ws->dir_y2), &(h->dir_y), &(h->dir_y));
  poly_frac_mul(&(ws->dir_xy), &(h->dir_x), &(h->dir_y));
  poly_frac_add(&(ws->dir_norm), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->dir_x2), &(ws->dir_y2));
  poly_frac_mul(&(ws->dir_norm2), &(ws->dir_norm), &(ws->dir_norm));

  poly_frac_mul(&(ws->center_dot_x), &(h->dir_x), &(h->center.x));
  poly_frac_mul(&(ws->center_dot_y), &(h->dir_y), &(h->center.y));
  poly_frac_add(&(ws->center_dot), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->center_dot_x), &(ws->center_dot_y));
  poly_frac_sub(&(ws->neg_center_dot), ws->sub_tmp1, ws->sub_tmp2,
                zero, &(ws->center_dot));

  poly_frac_mul(&(ws->center_cross_x), &(h->dir_y), &(h->center.x));
  poly_frac_mul(&(ws->center_cross_y), &(h->dir_x), &(h->center.y));
  poly_frac_sub(&(ws->center_cross), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->center_cross_x), &(ws->center_cross_y));

  /* A = s^2*dx^2 - r^2*dy^2. */
  poly_frac_mul(&(ws->tmp1), &(ws->imag2), &(ws->dir_x2));
  poly_frac_mul(&(ws->tmp2), &(ws->real2), &(ws->dir_y2));
  poly_frac_sub(&(ws->raw.A), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp1), &(ws->tmp2));

  /* B = 2*(s^2+r^2)*dx*dy. */
  poly_frac_add(&(ws->tmp1), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->imag2), &(ws->real2));
  poly_frac_mul(&(ws->tmp2), &(ws->tmp1), &(ws->dir_xy));
  poly_frac_mul(&(ws->raw.B), two, &(ws->tmp2));

  /* C = s^2*dy^2 - r^2*dx^2. */
  poly_frac_mul(&(ws->tmp1), &(ws->imag2), &(ws->dir_y2));
  poly_frac_mul(&(ws->tmp2), &(ws->real2), &(ws->dir_x2));
  poly_frac_sub(&(ws->raw.C), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp1), &(ws->tmp2));

  /*
   * D = 2*s^2*dx*(-center_dot) + 2*r^2*dy*center_cross.
   */
  poly_frac_mul(&(ws->tmp1), &(ws->imag2), &(h->dir_x));
  poly_frac_mul(&(ws->tmp2), &(ws->tmp1), &(ws->neg_center_dot));
  poly_frac_mul(&(ws->tmp3), two, &(ws->tmp2));
  poly_frac_mul(&(ws->tmp4), &(ws->real2), &(h->dir_y));
  poly_frac_mul(&(ws->tmp5), &(ws->tmp4), &(ws->center_cross));
  poly_frac_mul(&(ws->tmp6), two, &(ws->tmp5));
  poly_frac_add(&(ws->raw.D), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp3), &(ws->tmp6));

  /*
   * E = 2*s^2*dy*(-center_dot) - 2*r^2*dx*center_cross.
   */
  poly_frac_mul(&(ws->tmp1), &(ws->imag2), &(h->dir_y));
  poly_frac_mul(&(ws->tmp2), &(ws->tmp1), &(ws->neg_center_dot));
  poly_frac_mul(&(ws->tmp3), two, &(ws->tmp2));
  poly_frac_mul(&(ws->tmp4), &(ws->real2), &(h->dir_x));
  poly_frac_mul(&(ws->tmp5), &(ws->tmp4), &(ws->center_cross));
  poly_frac_mul(&(ws->tmp6), two, &(ws->tmp5));
  poly_frac_sub(&(ws->raw.E), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp3), &(ws->tmp6));

  /*
   * F = s^2*(-center_dot)^2
   *     - r^2*center_cross^2
   *     - r^2*s^2*(dx^2+dy^2)^2.
   */
  poly_frac_mul(&(ws->neg_center_dot2),
                &(ws->neg_center_dot), &(ws->neg_center_dot));
  poly_frac_mul(&(ws->center_cross2),
                &(ws->center_cross), &(ws->center_cross));
  poly_frac_mul(&(ws->tmp1), &(ws->imag2), &(ws->neg_center_dot2));
  poly_frac_mul(&(ws->tmp2), &(ws->real2), &(ws->center_cross2));
  poly_frac_sub(&(ws->tmp3), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp1), &(ws->tmp2));
  poly_frac_mul(&(ws->tmp4), &(ws->real2), &(ws->imag2));
  poly_frac_mul(&(ws->tmp5), &(ws->tmp4), &(ws->dir_norm2));
  poly_frac_sub(&(ws->raw.F), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp3), &(ws->tmp5));

  return ws->raw;
}

struct rat_conic rat_hyperbola_conic_coeffs(struct rat_hyperbola_conic_workspace *ws,
                                            struct rat_hyperbola *h,
                                            struct rat_poly *zero,
                                            struct rat_poly *two)
{
  rat_hyperbola_conic_raw(ws, h, zero, two);
  return rat_conic_normalize(&(ws->normalize_ws), &(ws->raw));
}
