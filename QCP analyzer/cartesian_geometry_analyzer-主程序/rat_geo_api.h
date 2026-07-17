#include "rat_geo_def.h"
#include "rat_poly_ops.h"

/* The returned angle descriptor reuses buffers stored in ws->out. */
static inline struct rat_angle line_angle(struct rat_line_angle_workspace *ws,
                                          struct rat_line *l1,
                                          struct rat_line *l2)
{
  line_angle_impl(ws, l1, l2);
  return ws->out;
}

static inline int line_parallel(struct rat_line_angle_workspace *ws,
                                struct rat_line *l1,
                                struct rat_line *l2)
{
  line_angle_impl(ws, l1, l2);
  return rat_poly_is_zero(&(ws->out.det));
}

static inline int line_perpendicular(struct rat_line_angle_workspace *ws,
                                     struct rat_line *l1,
                                     struct rat_line *l2)
{
  line_angle_impl(ws, l1, l2);
  return rat_poly_is_zero(&(ws->out.dot));
}

/*
 * tan(theta) = det / dot.
 * This is undefined when angle->dot is zero.
 * The returned rational polynomial descriptor reuses buffers stored in out.
 */
static inline struct rat_poly rat_angle_tan(struct rat_poly *out,
                                            struct rat_angle *angle)
{
  poly_frac_div(out, &(angle->det), &(angle->dot));
  return *out;
}

/*
 * If tan(alpha) = det1 / dot1 and tan(beta) = det2 / dot2, then
 * tan(alpha + beta) = (det1 * dot2 + dot1 * det2) / (dot1 * dot2 - det1 * det2).
 * The returned angle descriptor reuses buffers stored in ws->out.
 */
static inline struct rat_angle rat_angle_sum(struct rat_angle_sum_workspace *ws,
                                             struct rat_angle *a1,
                                             struct rat_angle *a2)
{
  poly_frac_mul(&(ws->tmp_mul1), &(a1->det), &(a2->dot));
  poly_frac_mul(&(ws->tmp_mul2), &(a1->dot), &(a2->det));
  poly_frac_add(&(ws->out.det), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp_mul1), &(ws->tmp_mul2));

  poly_frac_mul(&(ws->tmp_mul1), &(a1->dot), &(a2->dot));
  poly_frac_mul(&(ws->tmp_mul2), &(a1->det), &(a2->det));
  poly_frac_sub(&(ws->out.dot), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp_mul1), &(ws->tmp_mul2));

  return ws->out;
}

/* The returned raw/projective line descriptor reuses buffers stored in ws->out. */
static inline struct rat_line rat_line_from_points(struct rat_line_from_points_workspace *ws,
                                                   struct rat_point *p1,
                                                   struct rat_point *p2)
{
  rat_line_from_points_impl(ws, p1, p2);
  return ws->out;
}

/*
 * Normalize a nonvertical line by dividing all coefficients by -B.
 * The implementation pads A, B and C to a common active length before calling
 * the existing same-dimension rational-polynomial division interface.
 */
static inline struct rat_line rat_line_normalize_nonvertical(
  struct rat_line_normalize_workspace *ws, struct rat_line *raw)
{
  int target_num_deg = raw->A.num_deg;
  if (target_num_deg < raw->B.num_deg) {
    target_num_deg = raw->B.num_deg;
  }
  if (target_num_deg < raw->C.num_deg) {
    target_num_deg = raw->C.num_deg;
  }

  int target_den_deg = raw->A.den_deg;
  if (target_den_deg < raw->B.den_deg) {
    target_den_deg = raw->B.den_deg;
  }
  if (target_den_deg < raw->C.den_deg) {
    target_den_deg = raw->C.den_deg;
  }

  rat_line_normalize_nonvertical_impl(ws, raw, target_num_deg, target_den_deg);
  return ws->out;
}

/*
 * Normalize a vertical line by dividing all coefficients by A.
 * The implementation pads A, B and C to a common active length before calling
 * the existing same-dimension rational-polynomial division interface.
 */
static inline struct rat_line rat_line_normalize_vertical(
  struct rat_line_normalize_workspace *ws, struct rat_line *raw)
{
  int target_num_deg = raw->A.num_deg;
  if (target_num_deg < raw->B.num_deg) {
    target_num_deg = raw->B.num_deg;
  }
  if (target_num_deg < raw->C.num_deg) {
    target_num_deg = raw->C.num_deg;
  }

  int target_den_deg = raw->A.den_deg;
  if (target_den_deg < raw->B.den_deg) {
    target_den_deg = raw->B.den_deg;
  }
  if (target_den_deg < raw->C.den_deg) {
    target_den_deg = raw->C.den_deg;
  }

  rat_line_normalize_vertical_impl(ws, raw, target_num_deg, target_den_deg);
  return ws->out;
}

static inline struct rat_line rat_line_normalize(
  struct rat_line_normalize_workspace *ws, struct rat_line *raw)
{
  if (rat_poly_is_zero(&(raw->B))) {
    rat_line_normalize_vertical(ws, raw);
  } else {
    rat_line_normalize_nonvertical(ws, raw);
  }
  return ws->out;
}

static inline struct rat_line rat_line_through_point_parallel(
  struct rat_line_through_point_angle_workspace *ws,
  struct rat_line *base,
  struct rat_point *point)
{
  rat_line_through_point_parallel_impl(ws, base, point,
                                       base->A.num_deg, base->A.den_deg);
  return ws->out;
}

static inline struct rat_line rat_line_through_point_perpendicular(
  struct rat_line_through_point_angle_workspace *ws,
  struct rat_line *base,
  struct rat_point *point)
{
  rat_line_through_point_perpendicular_impl(ws, base, point,
                                            base->A.num_deg, base->A.den_deg);
  return ws->out;
}

static inline struct rat_line rat_line_through_point_angle(
  struct rat_line_through_point_angle_workspace *ws,
  struct rat_line *base,
  struct rat_point *point,
  struct rat_angle *angle,
  int orientation)
{
  if (orientation < 0) {
    rat_line_through_point_angle_negative_impl(ws, base, point, angle,
                                               base->A.num_deg, base->A.den_deg);
  } else {
    rat_line_through_point_angle_positive_impl(ws, base, point, angle,
                                               base->A.num_deg, base->A.den_deg);
  }
  return ws->out;
}

/* The returned point descriptor reuses buffers stored in ws->out. */
static inline struct rat_point line_intersection(struct rat_line_intersection_workspace *ws,
                                                 struct rat_line *l1,
                                                 struct rat_line *l2)
{
  line_intersection_impl(ws, l1, l2);
  return ws->out;
}

/* The returned point descriptor reuses buffers stored in ws->out. */
static inline struct rat_point rat_ellipse_param_point(
  struct rat_ellipse_param_workspace *ws,
  struct rat_ellipse *e,
  struct rat_poly *t,
  struct rat_poly *one,
  struct rat_poly *two)
{
  rat_ellipse_param_point_impl(ws, e, t, one, two);
  return ws->out;
}

/* Same runtime behavior as rat_ellipse_param_point; kept for API symmetry. */
static inline struct rat_point rat_ellipse_param_pair(
  struct rat_ellipse_param_workspace *ws,
  struct rat_ellipse *e,
  struct rat_poly *t,
  struct rat_poly *one,
  struct rat_poly *two)
{
  rat_ellipse_param_point_impl(ws, e, t, one, two);
  return ws->out;
}
