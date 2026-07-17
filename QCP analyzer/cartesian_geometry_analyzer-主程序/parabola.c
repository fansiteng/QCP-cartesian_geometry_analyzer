#include "int_array_def.h"
#include "rat_geo_def.h"
#include "rat_poly_ops.h"

/*
 * Parabola model:
 *
 *   U = axial_scale * (dir_x, dir_y)
 *   V = lateral_scale * (-dir_y, dir_x)
 *   P = vertex + t^2 U + t V
 *
 * Unlike ellipse/hyperbola parameterizations, this polynomial form does not
 * introduce a finite missed point.
 */

struct rat_parabola rat_parabola_make(struct rat_point vertex,
                                      struct rat_poly axial_scale,
                                      struct rat_poly lateral_scale,
                                      struct rat_poly dir_x,
                                      struct rat_poly dir_y)
{
  struct rat_parabola p;
  p.vertex = vertex;
  p.axial_scale = axial_scale;
  p.lateral_scale = lateral_scale;
  p.dir_x = dir_x;
  p.dir_y = dir_y;
  return p;
}

struct rat_point rat_parabola_param_point(struct rat_parabola_param_workspace *ws,
                                          struct rat_parabola *p,
                                          struct rat_poly *t)
{
  poly_frac_mul(&(ws->t2), t, t);
  poly_frac_mul(&(ws->axial_t2), &(p->axial_scale), &(ws->t2));
  poly_frac_mul(&(ws->lateral_t), &(p->lateral_scale), t);

  poly_frac_mul(&(ws->axial_x), &(ws->axial_t2), &(p->dir_x));
  poly_frac_mul(&(ws->lateral_x), &(ws->lateral_t), &(p->dir_y));
  poly_frac_sub(&(ws->x_shift), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->axial_x), &(ws->lateral_x));
  poly_frac_add(&(ws->out.x), ws->sub_tmp1, ws->sub_tmp2,
                &(p->vertex.x), &(ws->x_shift));

  poly_frac_mul(&(ws->axial_y), &(ws->axial_t2), &(p->dir_y));
  poly_frac_mul(&(ws->lateral_y), &(ws->lateral_t), &(p->dir_x));
  poly_frac_add(&(ws->y_shift), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->axial_y), &(ws->lateral_y));
  poly_frac_add(&(ws->out.y), ws->sub_tmp1, ws->sub_tmp2,
                &(p->vertex.y), &(ws->y_shift));

  return ws->out;
}

struct rat_point rat_parabola_param_pair(struct rat_parabola_param_workspace *ws,
                                         struct rat_parabola *p,
                                         struct rat_poly *t)
{
  return rat_parabola_param_point(ws, p, t);
}

struct rat_conic rat_parabola_conic_raw(struct rat_parabola_conic_workspace *ws,
                                        struct rat_parabola *p,
                                        struct rat_poly *zero,
                                        struct rat_poly *two)
{
  /*
   * Let q=(x-vx,y-vy), a=axial_scale, b=lateral_scale,
   * dx=dir_x, dy=dir_y.
   *
   * L1 = dx*(x-vx) + dy*(y-vy)
   * L2 = dx*(y-vy) - dy*(x-vx)
   * N  = dx^2 + dy^2
   *
   * The raw equation is:
   *   a*N*L2^2 - b^2*N^2*L1 = 0.
   */
  poly_frac_mul(&(ws->dir_x2), &(p->dir_x), &(p->dir_x));
  poly_frac_mul(&(ws->dir_y2), &(p->dir_y), &(p->dir_y));
  poly_frac_mul(&(ws->dir_xy), &(p->dir_x), &(p->dir_y));
  poly_frac_add(&(ws->dir_norm), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->dir_x2), &(ws->dir_y2));
  poly_frac_mul(&(ws->dir_norm2), &(ws->dir_norm), &(ws->dir_norm));

  poly_frac_mul(&(ws->axial_dir_norm), &(p->axial_scale), &(ws->dir_norm));
  poly_frac_mul(&(ws->lateral2), &(p->lateral_scale), &(p->lateral_scale));
  poly_frac_mul(&(ws->lateral_norm2), &(ws->lateral2), &(ws->dir_norm2));

  poly_frac_mul(&(ws->vertex_dot_x), &(p->dir_x), &(p->vertex.x));
  poly_frac_mul(&(ws->vertex_dot_y), &(p->dir_y), &(p->vertex.y));
  poly_frac_add(&(ws->vertex_dot), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->vertex_dot_x), &(ws->vertex_dot_y));

  poly_frac_mul(&(ws->vertex_cross_x), &(p->dir_y), &(p->vertex.x));
  poly_frac_mul(&(ws->vertex_cross_y), &(p->dir_x), &(p->vertex.y));
  poly_frac_sub(&(ws->vertex_cross), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->vertex_cross_x), &(ws->vertex_cross_y));
  poly_frac_mul(&(ws->vertex_cross2),
                &(ws->vertex_cross), &(ws->vertex_cross));

  /* A = a*N*dy^2. */
  poly_frac_mul(&(ws->raw.A), &(ws->axial_dir_norm), &(ws->dir_y2));

  /* B = -2*a*N*dx*dy. */
  poly_frac_mul(&(ws->tmp1), &(ws->axial_dir_norm), &(ws->dir_xy));
  poly_frac_mul(&(ws->tmp2), two, &(ws->tmp1));
  poly_frac_sub(&(ws->raw.B), ws->sub_tmp1, ws->sub_tmp2,
                zero, &(ws->tmp2));

  /* C = a*N*dx^2. */
  poly_frac_mul(&(ws->raw.C), &(ws->axial_dir_norm), &(ws->dir_x2));

  /* D = -2*a*N*dy*vertex_cross - b^2*N^2*dx. */
  poly_frac_mul(&(ws->tmp1), &(ws->axial_dir_norm), &(p->dir_y));
  poly_frac_mul(&(ws->tmp2), &(ws->tmp1), &(ws->vertex_cross));
  poly_frac_mul(&(ws->tmp3), two, &(ws->tmp2));
  poly_frac_sub(&(ws->tmp4), ws->sub_tmp1, ws->sub_tmp2,
                zero, &(ws->tmp3));
  poly_frac_mul(&(ws->tmp5), &(ws->lateral_norm2), &(p->dir_x));
  poly_frac_sub(&(ws->raw.D), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp4), &(ws->tmp5));

  /* E = 2*a*N*dx*vertex_cross - b^2*N^2*dy. */
  poly_frac_mul(&(ws->tmp1), &(ws->axial_dir_norm), &(p->dir_x));
  poly_frac_mul(&(ws->tmp2), &(ws->tmp1), &(ws->vertex_cross));
  poly_frac_mul(&(ws->tmp3), two, &(ws->tmp2));
  poly_frac_mul(&(ws->tmp4), &(ws->lateral_norm2), &(p->dir_y));
  poly_frac_sub(&(ws->raw.E), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp3), &(ws->tmp4));

  /* F = a*N*vertex_cross^2 + b^2*N^2*vertex_dot. */
  poly_frac_mul(&(ws->tmp1), &(ws->axial_dir_norm), &(ws->vertex_cross2));
  poly_frac_mul(&(ws->tmp2), &(ws->lateral_norm2), &(ws->vertex_dot));
  poly_frac_add(&(ws->raw.F), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp1), &(ws->tmp2));

  return ws->raw;
}

struct rat_conic rat_parabola_conic_coeffs(struct rat_parabola_conic_workspace *ws,
                                           struct rat_parabola *p,
                                           struct rat_poly *zero,
                                           struct rat_poly *two)
{
  rat_parabola_conic_raw(ws, p, zero, two);
  return rat_conic_normalize(&(ws->normalize_ws), &(ws->raw));
}
