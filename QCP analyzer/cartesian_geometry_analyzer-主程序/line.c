#include "int_array_def.h"
#include "rat_geo_def.h"
#include "rat_poly_ops.h"
#include "rat_poly_extra.h"

/*
 * Build the projective line through two rational points.
 *
 *   A = y1 - y2
 *   B = x2 - x1
 *   C = x1*y2 - x2*y1
 *
 * The result satisfies A*x + B*y + C = 0 for both input points.  This
 * function intentionally does not normalize the line to B=-1 or B=0:
 * normalization first pads A, B and C to a common active length, then uses
 * the rational-polynomial division interface.
 */
void rat_line_from_points_impl(struct rat_line_from_points_workspace *ws,
                               struct rat_point *p1,
                               struct rat_point *p2)
/*@ With out_A_num out_A_den old_out_A_num_deg old_out_A_den_deg
         out_B_num out_B_den old_out_B_num_deg old_out_B_den_deg
         out_C_num out_C_den old_out_C_num_deg old_out_C_den_deg
         tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg
         tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg
         sub_tmp_a1 sub_tmp_a2 sub_tmp_b1 sub_tmp_b2 sub_tmp_c1 sub_tmp_c2
         p1_x_num p1_x_den p1_y_num p1_y_den
         p2_x_num p2_x_den p2_y_num p2_y_den
         n m
         lp1_x_num lp1_x_den lp1_y_num lp1_y_den
         lp2_x_num lp2_x_den lp2_y_num lp2_y_den
    Require ws != 0 && p1 != 0 && p2 != 0 &&
            &(ws->out.A) != 0 &&
            &(ws->out.B) != 0 &&
            &(ws->out.C) != 0 &&
            &(ws->tmp_mul1) != 0 &&
            &(ws->tmp_mul2) != 0 &&
            &(p1->x) != 0 &&
            &(p1->y) != 0 &&
            &(p2->x) != 0 &&
            &(p2->y) != 0 &&
            sub_tmp_a1 != 0 &&
            sub_tmp_a2 != 0 &&
            sub_tmp_b1 != 0 &&
            sub_tmp_b2 != 0 &&
            sub_tmp_c1 != 0 &&
            sub_tmp_c2 != 0 &&
            poly_frac_sub_call_ready_Z
              (lp1_y_num, lp1_y_den, lp2_y_num, lp2_y_den, n, m) &&
            poly_frac_sub_call_ready_Z
              (lp2_x_num, lp2_x_den, lp1_x_num, lp1_x_den, n, m) &&
            poly_frac_mul_call_ready_Z
              (lp1_x_num, lp1_x_den, lp2_y_num, lp2_y_den, n, m) &&
            poly_frac_mul_call_ready_Z
              (lp2_x_num, lp2_x_den, lp1_y_num, lp1_y_den, n, m) &&
            poly_frac_sub_call_ready_Z
              (poly_frac_mul_num_Z(lp1_x_num, lp2_y_num),
               poly_frac_mul_den_Z(lp1_x_den, lp2_y_den),
               poly_frac_mul_num_Z(lp2_x_num, lp1_y_num),
               poly_frac_mul_den_Z(lp2_x_den, lp1_y_den),
               n + n - 1, m + m - 1) &&
            rat_poly_store_undef_Z
              (&(ws->out.A), out_A_num, out_A_den,
               old_out_A_num_deg, old_out_A_den_deg,
               n + m - 1, m + m - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.B), out_B_num, out_B_den,
               old_out_B_num_deg, old_out_B_den_deg,
               n + m - 1, m + m - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.C), out_C_num, out_C_den,
               old_out_C_num_deg, old_out_C_den_deg,
               ((n + n - 1) + (m + m - 1) - 1),
               ((m + m - 1) + (m + m - 1) - 1)) *
            poly_frac_mul_call_frame_Z
              (&(ws->tmp_mul1), &(p1->x), &(p2->y),
               tmp_mul1_num, tmp_mul1_den,
               p1_x_num, p1_x_den, p2_y_num, p2_y_den,
               old_tmp_mul1_num_deg, old_tmp_mul1_den_deg,
               n, m, lp1_x_num, lp1_x_den, lp2_y_num, lp2_y_den) *
            poly_frac_mul_call_frame_Z
              (&(ws->tmp_mul2), &(p2->x), &(p1->y),
               tmp_mul2_num, tmp_mul2_den,
               p2_x_num, p2_x_den, p1_y_num, p1_y_den,
               old_tmp_mul2_num_deg, old_tmp_mul2_den_deg,
               n, m, lp2_x_num, lp2_x_den, lp1_y_num, lp1_y_den) *
            store(&(ws->sub_tmp_a1), int*, sub_tmp_a1) *
            store(&(ws->sub_tmp_a2), int*, sub_tmp_a2) *
            store(&(ws->sub_tmp_b1), int*, sub_tmp_b1) *
            store(&(ws->sub_tmp_b2), int*, sub_tmp_b2) *
            store(&(ws->sub_tmp_c1), int*, sub_tmp_c1) *
            store(&(ws->sub_tmp_c2), int*, sub_tmp_c2) *
            IntArray::undef_full(sub_tmp_a1, n + m - 1) *
            IntArray::undef_full(sub_tmp_a2, n + m - 1) *
            IntArray::undef_full(sub_tmp_b1, n + m - 1) *
            IntArray::undef_full(sub_tmp_b2, n + m - 1) *
            IntArray::undef_full(sub_tmp_c1, ((n + n - 1) + (m + m - 1) - 1)) *
            IntArray::undef_full(sub_tmp_c2, ((n + n - 1) + (m + m - 1) - 1))
    Ensure poly_frac_sub_spec_R
             (lp1_y_num, lp1_y_den, lp2_y_num, lp2_y_den,
              poly_frac_sub_num_Z(lp1_y_num, lp1_y_den, lp2_y_num, lp2_y_den),
              poly_frac_sub_den_Z(lp1_y_den, lp2_y_den)) &&
           poly_frac_sub_spec_R
             (lp2_x_num, lp2_x_den, lp1_x_num, lp1_x_den,
              poly_frac_sub_num_Z(lp2_x_num, lp2_x_den, lp1_x_num, lp1_x_den),
              poly_frac_sub_den_Z(lp2_x_den, lp1_x_den)) &&
           poly_frac_mul_spec_R
             (lp1_x_num, lp1_x_den, lp2_y_num, lp2_y_den,
              poly_frac_mul_num_Z(lp1_x_num, lp2_y_num),
              poly_frac_mul_den_Z(lp1_x_den, lp2_y_den)) &&
           poly_frac_mul_spec_R
             (lp2_x_num, lp2_x_den, lp1_y_num, lp1_y_den,
              poly_frac_mul_num_Z(lp2_x_num, lp1_y_num),
              poly_frac_mul_den_Z(lp2_x_den, lp1_y_den)) &&
           poly_frac_sub_spec_R
             (poly_frac_mul_num_Z(lp1_x_num, lp2_y_num),
              poly_frac_mul_den_Z(lp1_x_den, lp2_y_den),
              poly_frac_mul_num_Z(lp2_x_num, lp1_y_num),
              poly_frac_mul_den_Z(lp2_x_den, lp1_y_den),
              poly_frac_sub_num_Z
                (poly_frac_mul_num_Z(lp1_x_num, lp2_y_num),
                 poly_frac_mul_den_Z(lp1_x_den, lp2_y_den),
                 poly_frac_mul_num_Z(lp2_x_num, lp1_y_num),
                 poly_frac_mul_den_Z(lp2_x_den, lp1_y_den)),
              poly_frac_sub_den_Z
                (poly_frac_mul_den_Z(lp1_x_den, lp2_y_den),
                 poly_frac_mul_den_Z(lp2_x_den, lp1_y_den))) &&
           rat_poly_store_Z
             (&(ws->out.A), out_A_num, out_A_den,
              n + m - 1, m + m - 1,
              poly_frac_sub_num_Z(lp1_y_num, lp1_y_den, lp2_y_num, lp2_y_den),
              poly_frac_sub_den_Z(lp1_y_den, lp2_y_den)) *
           rat_poly_store_Z
             (&(ws->out.B), out_B_num, out_B_den,
              n + m - 1, m + m - 1,
              poly_frac_sub_num_Z(lp2_x_num, lp2_x_den, lp1_x_num, lp1_x_den),
              poly_frac_sub_den_Z(lp2_x_den, lp1_x_den)) *
           rat_poly_store_Z
             (&(ws->out.C), out_C_num, out_C_den,
              ((n + n - 1) + (m + m - 1) - 1),
              ((m + m - 1) + (m + m - 1) - 1),
              poly_frac_sub_num_Z
                (poly_frac_mul_num_Z(lp1_x_num, lp2_y_num),
                 poly_frac_mul_den_Z(lp1_x_den, lp2_y_den),
                 poly_frac_mul_num_Z(lp2_x_num, lp1_y_num),
                 poly_frac_mul_den_Z(lp2_x_den, lp1_y_den)),
              poly_frac_sub_den_Z
                (poly_frac_mul_den_Z(lp1_x_den, lp2_y_den),
                 poly_frac_mul_den_Z(lp2_x_den, lp1_y_den))) *
           rat_poly_store_Z
             (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
              n + n - 1, m + m - 1,
              poly_frac_mul_num_Z(lp1_x_num, lp2_y_num),
              poly_frac_mul_den_Z(lp1_x_den, lp2_y_den)) *
           rat_poly_store_Z
             (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
              n + n - 1, m + m - 1,
              poly_frac_mul_num_Z(lp2_x_num, lp1_y_num),
              poly_frac_mul_den_Z(lp2_x_den, lp1_y_den)) *
           store(&(ws->sub_tmp_a1), int*, sub_tmp_a1) *
           store(&(ws->sub_tmp_a2), int*, sub_tmp_a2) *
           store(&(ws->sub_tmp_b1), int*, sub_tmp_b1) *
           store(&(ws->sub_tmp_b2), int*, sub_tmp_b2) *
           store(&(ws->sub_tmp_c1), int*, sub_tmp_c1) *
           store(&(ws->sub_tmp_c2), int*, sub_tmp_c2) *
           rat_poly_store_Z
             (&(p1->x), p1_x_num, p1_x_den, n, m,
              lp1_x_num, lp1_x_den) *
           rat_poly_store_Z
             (&(p1->y), p1_y_num, p1_y_den, n, m,
              lp1_y_num, lp1_y_den) *
           rat_poly_store_Z
             (&(p2->x), p2_x_num, p2_x_den, n, m,
              lp2_x_num, lp2_x_den) *
           rat_poly_store_Z
             (&(p2->y), p2_y_num, p2_y_den, n, m,
              lp2_y_num, lp2_y_den) *
           IntArray::full
             (sub_tmp_a1, n + m - 1, poly_mul_Z(lp1_y_num, lp2_y_den)) *
           IntArray::full
             (sub_tmp_a2, n + m - 1, poly_mul_Z(lp2_y_num, lp1_y_den)) *
           IntArray::full
             (sub_tmp_b1, n + m - 1, poly_mul_Z(lp2_x_num, lp1_x_den)) *
           IntArray::full
             (sub_tmp_b2, n + m - 1, poly_mul_Z(lp1_x_num, lp2_x_den)) *
           IntArray::full
             (sub_tmp_c1, ((n + n - 1) + (m + m - 1) - 1),
              poly_mul_Z
                (poly_frac_mul_num_Z(lp1_x_num, lp2_y_num),
                 poly_frac_mul_den_Z(lp2_x_den, lp1_y_den))) *
           IntArray::full
             (sub_tmp_c2, ((n + n - 1) + (m + m - 1) - 1),
              poly_mul_Z
                (poly_frac_mul_num_Z(lp2_x_num, lp1_y_num),
                 poly_frac_mul_den_Z(lp1_x_den, lp2_y_den))) *
           emp
*/
{
  poly_frac_mul(&(ws->tmp_mul1), &(p1->x), &(p2->y));
  poly_frac_mul(&(ws->tmp_mul2), &(p2->x), &(p1->y));
  poly_frac_sub(&(ws->out.A), ws->sub_tmp_a1, ws->sub_tmp_a2,
                &(p1->y), &(p2->y));
  poly_frac_sub(&(ws->out.B), ws->sub_tmp_b1, ws->sub_tmp_b2,
                &(p2->x), &(p1->x));
  poly_frac_sub(&(ws->out.C), ws->sub_tmp_c1, ws->sub_tmp_c2,
                &(ws->tmp_mul1), &(ws->tmp_mul2));
  return;
}

/*
 * Normalize a nonvertical projective line by dividing by -B:
 *
 *   (A, B, C) ~ (A / -B, B / -B, C / -B)
 *
 * The resulting B coefficient is -1.  A, B and C are padded to a common
 * active length before division, so this can consume raw/projective lines
 * produced by rat_line_from_points_impl.
 */
void rat_line_normalize_nonvertical_impl(struct rat_line_normalize_workspace *ws,
                                         struct rat_line *raw,
                                         int target_num_deg,
                                         int target_den_deg)
/*@ With out_A_num out_A_den old_out_A_num_deg old_out_A_den_deg
         out_B_num out_B_den old_out_B_num_deg old_out_B_den_deg
         out_C_num out_C_den old_out_C_num_deg old_out_C_den_deg
         pad_A_num pad_A_den old_pad_A_num_deg old_pad_A_den_deg
         pad_B_num pad_B_den old_pad_B_num_deg old_pad_B_den_deg
         pad_C_num pad_C_den old_pad_C_num_deg old_pad_C_den_deg
         neg_B_num neg_B_den old_neg_B_num_deg old_neg_B_den_deg
         raw_A_num raw_A_den raw_B_num raw_B_den raw_C_num raw_C_den
         an am bn bm cn cm
         la_num la_den lb_num lb_den lc_num lc_den
    Require ws != 0 && raw != 0 &&
            &(ws->out.A) != 0 &&
            &(ws->out.B) != 0 &&
            &(ws->out.C) != 0 &&
            &(ws->pad_A) != 0 &&
            &(ws->pad_B) != 0 &&
            &(ws->pad_C) != 0 &&
            &(ws->neg_B) != 0 &&
            &(raw->A) != 0 &&
            &(raw->B) != 0 &&
            &(raw->C) != 0 &&
            rat_poly_pad_call_ready_Z
              (la_num, la_den, an, am, target_num_deg, target_den_deg) &&
            rat_poly_pad_call_ready_Z
              (lb_num, lb_den, bn, bm, target_num_deg, target_den_deg) &&
            rat_poly_pad_call_ready_Z
              (lc_num, lc_den, cn, cm, target_num_deg, target_den_deg) &&
            rat_poly_neg_call_ready_Z
              (poly_pad_Z(lb_num, target_num_deg),
               poly_pad_Z(lb_den, target_den_deg),
               target_num_deg, target_den_deg) &&
            poly_frac_div_call_ready_Z
              (poly_pad_Z(la_num, target_num_deg),
               poly_pad_Z(la_den, target_den_deg),
               poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)),
               poly_pad_Z(lb_den, target_den_deg),
               target_num_deg, target_den_deg) &&
            poly_frac_div_call_ready_Z
              (poly_pad_Z(lb_num, target_num_deg),
               poly_pad_Z(lb_den, target_den_deg),
               poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)),
               poly_pad_Z(lb_den, target_den_deg),
               target_num_deg, target_den_deg) &&
            poly_frac_div_call_ready_Z
              (poly_pad_Z(lc_num, target_num_deg),
               poly_pad_Z(lc_den, target_den_deg),
               poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)),
               poly_pad_Z(lb_den, target_den_deg),
               target_num_deg, target_den_deg) &&
            rat_poly_store_undef_Z
              (&(ws->out.A), out_A_num, out_A_den,
               old_out_A_num_deg, old_out_A_den_deg,
               target_num_deg + target_den_deg - 1,
               target_den_deg + target_num_deg - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.B), out_B_num, out_B_den,
               old_out_B_num_deg, old_out_B_den_deg,
               target_num_deg + target_den_deg - 1,
               target_den_deg + target_num_deg - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.C), out_C_num, out_C_den,
               old_out_C_num_deg, old_out_C_den_deg,
               target_num_deg + target_den_deg - 1,
               target_den_deg + target_num_deg - 1) *
            rat_poly_store_undef_Z
              (&(ws->pad_A), pad_A_num, pad_A_den,
               old_pad_A_num_deg, old_pad_A_den_deg,
               target_num_deg, target_den_deg) *
            rat_poly_store_undef_Z
              (&(ws->pad_B), pad_B_num, pad_B_den,
               old_pad_B_num_deg, old_pad_B_den_deg,
               target_num_deg, target_den_deg) *
            rat_poly_store_undef_Z
              (&(ws->pad_C), pad_C_num, pad_C_den,
               old_pad_C_num_deg, old_pad_C_den_deg,
               target_num_deg, target_den_deg) *
            rat_poly_store_undef_Z
              (&(ws->neg_B), neg_B_num, neg_B_den,
               old_neg_B_num_deg, old_neg_B_den_deg,
               target_num_deg, target_den_deg) *
            rat_poly_store_Z(&(raw->A), raw_A_num, raw_A_den,
                             an, am, la_num, la_den) *
            rat_poly_store_Z(&(raw->B), raw_B_num, raw_B_den,
                             bn, bm, lb_num, lb_den) *
            rat_poly_store_Z(&(raw->C), raw_C_num, raw_C_den,
                             cn, cm, lc_num, lc_den)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den, target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) &&
           rat_poly_pad_spec_R
             (lb_num, lb_den, target_num_deg, target_den_deg,
              poly_pad_Z(lb_num, target_num_deg),
              poly_pad_Z(lb_den, target_den_deg)) &&
           rat_poly_pad_spec_R
             (lc_num, lc_den, target_num_deg, target_den_deg,
              poly_pad_Z(lc_num, target_num_deg),
              poly_pad_Z(lc_den, target_den_deg)) &&
           rat_poly_neg_spec_R
             (poly_pad_Z(lb_num, target_num_deg),
              poly_pad_Z(lb_den, target_den_deg),
              poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)),
              poly_pad_Z(lb_den, target_den_deg)) &&
           poly_frac_div_spec_R
             (poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg),
              poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)),
              poly_pad_Z(lb_den, target_den_deg),
              poly_frac_div_num_Z
                (poly_pad_Z(la_num, target_num_deg),
                 poly_pad_Z(lb_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(la_den, target_den_deg),
                 poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)))) &&
           poly_frac_div_spec_R
             (poly_pad_Z(lb_num, target_num_deg),
              poly_pad_Z(lb_den, target_den_deg),
              poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)),
              poly_pad_Z(lb_den, target_den_deg),
              poly_frac_div_num_Z
                (poly_pad_Z(lb_num, target_num_deg),
                 poly_pad_Z(lb_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(lb_den, target_den_deg),
                 poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)))) &&
           poly_frac_div_spec_R
             (poly_pad_Z(lc_num, target_num_deg),
              poly_pad_Z(lc_den, target_den_deg),
              poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)),
              poly_pad_Z(lb_den, target_den_deg),
              poly_frac_div_num_Z
                (poly_pad_Z(lc_num, target_num_deg),
                 poly_pad_Z(lb_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(lc_den, target_den_deg),
                 poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)))) &&
           rat_poly_store_Z
             (&(ws->out.A), out_A_num, out_A_den,
              target_num_deg + target_den_deg - 1,
              target_den_deg + target_num_deg - 1,
              poly_frac_div_num_Z
                (poly_pad_Z(la_num, target_num_deg),
                 poly_pad_Z(lb_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(la_den, target_den_deg),
                 poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)))) *
           rat_poly_store_Z
             (&(ws->out.B), out_B_num, out_B_den,
              target_num_deg + target_den_deg - 1,
              target_den_deg + target_num_deg - 1,
              poly_frac_div_num_Z
                (poly_pad_Z(lb_num, target_num_deg),
                 poly_pad_Z(lb_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(lb_den, target_den_deg),
                 poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)))) *
           rat_poly_store_Z
             (&(ws->out.C), out_C_num, out_C_den,
              target_num_deg + target_den_deg - 1,
              target_den_deg + target_num_deg - 1,
              poly_frac_div_num_Z
                (poly_pad_Z(lc_num, target_num_deg),
                 poly_pad_Z(lb_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(lc_den, target_den_deg),
                 poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)))) *
           rat_poly_store_Z
             (&(ws->pad_A), pad_A_num, pad_A_den,
              target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) *
           rat_poly_store_Z
             (&(ws->pad_B), pad_B_num, pad_B_den,
              target_num_deg, target_den_deg,
              poly_pad_Z(lb_num, target_num_deg),
              poly_pad_Z(lb_den, target_den_deg)) *
           rat_poly_store_Z
             (&(ws->pad_C), pad_C_num, pad_C_den,
              target_num_deg, target_den_deg,
              poly_pad_Z(lc_num, target_num_deg),
              poly_pad_Z(lc_den, target_den_deg)) *
           rat_poly_store_Z
             (&(ws->neg_B), neg_B_num, neg_B_den,
              target_num_deg, target_den_deg,
              poly_neg_Z(poly_pad_Z(lb_num, target_num_deg)),
              poly_pad_Z(lb_den, target_den_deg)) *
           rat_poly_store_Z(&(raw->A), raw_A_num, raw_A_den,
                            an, am, la_num, la_den) *
           rat_poly_store_Z(&(raw->B), raw_B_num, raw_B_den,
                            bn, bm, lb_num, lb_den) *
           rat_poly_store_Z(&(raw->C), raw_C_num, raw_C_den,
                            cn, cm, lc_num, lc_den)
*/
{
  rat_poly_pad(&(ws->pad_A), &(raw->A), target_num_deg, target_den_deg);
  rat_poly_pad(&(ws->pad_B), &(raw->B), target_num_deg, target_den_deg);
  rat_poly_pad(&(ws->pad_C), &(raw->C), target_num_deg, target_den_deg);
  rat_poly_neg(&(ws->neg_B), &(ws->pad_B));
  poly_frac_div(&(ws->out.A), &(ws->pad_A), &(ws->neg_B));
  poly_frac_div(&(ws->out.B), &(ws->pad_B), &(ws->neg_B));
  poly_frac_div(&(ws->out.C), &(ws->pad_C), &(ws->neg_B));
  return;
}

/*
 * Normalize a vertical projective line by dividing by A:
 *
 *   (A, B, C) ~ (A / A, B / A, C / A)
 *
 * The resulting A coefficient is 1; when the input is vertical, B is 0.
 */
void rat_line_normalize_vertical_impl(struct rat_line_normalize_workspace *ws,
                                      struct rat_line *raw,
                                      int target_num_deg,
                                      int target_den_deg)
/*@ With out_A_num out_A_den old_out_A_num_deg old_out_A_den_deg
         out_B_num out_B_den old_out_B_num_deg old_out_B_den_deg
         out_C_num out_C_den old_out_C_num_deg old_out_C_den_deg
         pad_A_num pad_A_den old_pad_A_num_deg old_pad_A_den_deg
         pad_B_num pad_B_den old_pad_B_num_deg old_pad_B_den_deg
         pad_C_num pad_C_den old_pad_C_num_deg old_pad_C_den_deg
         div_A_num div_A_den old_div_A_num_deg old_div_A_den_deg
         raw_A_num raw_A_den raw_B_num raw_B_den raw_C_num raw_C_den
         an am bn bm cn cm
         la_num la_den lb_num lb_den lc_num lc_den
    Require ws != 0 && raw != 0 &&
            &(ws->out.A) != 0 &&
            &(ws->out.B) != 0 &&
            &(ws->out.C) != 0 &&
            &(ws->pad_A) != 0 &&
            &(ws->pad_B) != 0 &&
            &(ws->pad_C) != 0 &&
            &(ws->neg_B) != 0 &&
            &(raw->A) != 0 &&
            &(raw->B) != 0 &&
            &(raw->C) != 0 &&
            rat_poly_pad_call_ready_Z
              (la_num, la_den, an, am, target_num_deg, target_den_deg) &&
            rat_poly_pad_call_ready_Z
              (lb_num, lb_den, bn, bm, target_num_deg, target_den_deg) &&
            rat_poly_pad_call_ready_Z
              (lc_num, lc_den, cn, cm, target_num_deg, target_den_deg) &&
            poly_frac_div_call_ready_Z
              (poly_pad_Z(la_num, target_num_deg),
               poly_pad_Z(la_den, target_den_deg),
               poly_pad_Z(la_num, target_num_deg),
               poly_pad_Z(la_den, target_den_deg),
               target_num_deg, target_den_deg) &&
            poly_frac_div_call_ready_Z
              (poly_pad_Z(lb_num, target_num_deg),
               poly_pad_Z(lb_den, target_den_deg),
               poly_pad_Z(la_num, target_num_deg),
               poly_pad_Z(la_den, target_den_deg),
               target_num_deg, target_den_deg) &&
            poly_frac_div_call_ready_Z
              (poly_pad_Z(lc_num, target_num_deg),
               poly_pad_Z(lc_den, target_den_deg),
               poly_pad_Z(la_num, target_num_deg),
               poly_pad_Z(la_den, target_den_deg),
               target_num_deg, target_den_deg) &&
            rat_poly_store_undef_Z
              (&(ws->out.A), out_A_num, out_A_den,
               old_out_A_num_deg, old_out_A_den_deg,
               target_num_deg + target_den_deg - 1,
               target_den_deg + target_num_deg - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.B), out_B_num, out_B_den,
               old_out_B_num_deg, old_out_B_den_deg,
               target_num_deg + target_den_deg - 1,
               target_den_deg + target_num_deg - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.C), out_C_num, out_C_den,
               old_out_C_num_deg, old_out_C_den_deg,
               target_num_deg + target_den_deg - 1,
               target_den_deg + target_num_deg - 1) *
            rat_poly_store_undef_Z
              (&(ws->pad_A), pad_A_num, pad_A_den,
               old_pad_A_num_deg, old_pad_A_den_deg,
               target_num_deg, target_den_deg) *
            rat_poly_store_undef_Z
              (&(ws->pad_B), pad_B_num, pad_B_den,
               old_pad_B_num_deg, old_pad_B_den_deg,
               target_num_deg, target_den_deg) *
            rat_poly_store_undef_Z
              (&(ws->pad_C), pad_C_num, pad_C_den,
               old_pad_C_num_deg, old_pad_C_den_deg,
               target_num_deg, target_den_deg) *
            rat_poly_store_undef_Z
              (&(ws->neg_B), div_A_num, div_A_den,
               old_div_A_num_deg, old_div_A_den_deg,
               target_num_deg, target_den_deg) *
            rat_poly_store_Z(&(raw->A), raw_A_num, raw_A_den,
                             an, am, la_num, la_den) *
            rat_poly_store_Z(&(raw->B), raw_B_num, raw_B_den,
                             bn, bm, lb_num, lb_den) *
            rat_poly_store_Z(&(raw->C), raw_C_num, raw_C_den,
                             cn, cm, lc_num, lc_den)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den, target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) &&
           rat_poly_pad_spec_R
             (lb_num, lb_den, target_num_deg, target_den_deg,
              poly_pad_Z(lb_num, target_num_deg),
              poly_pad_Z(lb_den, target_den_deg)) &&
           rat_poly_pad_spec_R
             (lc_num, lc_den, target_num_deg, target_den_deg,
              poly_pad_Z(lc_num, target_num_deg),
              poly_pad_Z(lc_den, target_den_deg)) &&
           rat_poly_pad_spec_R
             (la_num, la_den, target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) &&
           poly_frac_div_spec_R
             (poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg),
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg),
              poly_frac_div_num_Z
                (poly_pad_Z(la_num, target_num_deg),
                 poly_pad_Z(la_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(la_den, target_den_deg),
                 poly_pad_Z(la_num, target_num_deg))) &&
           poly_frac_div_spec_R
             (poly_pad_Z(lb_num, target_num_deg),
              poly_pad_Z(lb_den, target_den_deg),
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg),
              poly_frac_div_num_Z
                (poly_pad_Z(lb_num, target_num_deg),
                 poly_pad_Z(la_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(lb_den, target_den_deg),
                 poly_pad_Z(la_num, target_num_deg))) &&
           poly_frac_div_spec_R
             (poly_pad_Z(lc_num, target_num_deg),
              poly_pad_Z(lc_den, target_den_deg),
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg),
              poly_frac_div_num_Z
                (poly_pad_Z(lc_num, target_num_deg),
                 poly_pad_Z(la_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(lc_den, target_den_deg),
                 poly_pad_Z(la_num, target_num_deg))) &&
           rat_poly_store_Z
             (&(ws->out.A), out_A_num, out_A_den,
              target_num_deg + target_den_deg - 1,
              target_den_deg + target_num_deg - 1,
              poly_frac_div_num_Z
                (poly_pad_Z(la_num, target_num_deg),
                 poly_pad_Z(la_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(la_den, target_den_deg),
                 poly_pad_Z(la_num, target_num_deg))) *
           rat_poly_store_Z
             (&(ws->out.B), out_B_num, out_B_den,
              target_num_deg + target_den_deg - 1,
              target_den_deg + target_num_deg - 1,
              poly_frac_div_num_Z
                (poly_pad_Z(lb_num, target_num_deg),
                 poly_pad_Z(la_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(lb_den, target_den_deg),
                 poly_pad_Z(la_num, target_num_deg))) *
           rat_poly_store_Z
             (&(ws->out.C), out_C_num, out_C_den,
              target_num_deg + target_den_deg - 1,
              target_den_deg + target_num_deg - 1,
              poly_frac_div_num_Z
                (poly_pad_Z(lc_num, target_num_deg),
                 poly_pad_Z(la_den, target_den_deg)),
              poly_frac_div_den_Z
                (poly_pad_Z(lc_den, target_den_deg),
                 poly_pad_Z(la_num, target_num_deg))) *
           rat_poly_store_Z
             (&(ws->pad_A), pad_A_num, pad_A_den,
              target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) *
           rat_poly_store_Z
             (&(ws->pad_B), pad_B_num, pad_B_den,
              target_num_deg, target_den_deg,
              poly_pad_Z(lb_num, target_num_deg),
              poly_pad_Z(lb_den, target_den_deg)) *
           rat_poly_store_Z
             (&(ws->pad_C), pad_C_num, pad_C_den,
              target_num_deg, target_den_deg,
              poly_pad_Z(lc_num, target_num_deg),
              poly_pad_Z(lc_den, target_den_deg)) *
           rat_poly_store_Z
             (&(ws->neg_B), div_A_num, div_A_den,
              target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) *
           rat_poly_store_Z(&(raw->A), raw_A_num, raw_A_den,
                            an, am, la_num, la_den) *
           rat_poly_store_Z(&(raw->B), raw_B_num, raw_B_den,
                            bn, bm, lb_num, lb_den) *
           rat_poly_store_Z(&(raw->C), raw_C_num, raw_C_den,
                            cn, cm, lc_num, lc_den)
*/
{
  rat_poly_pad(&(ws->pad_A), &(raw->A), target_num_deg, target_den_deg);
  rat_poly_pad(&(ws->pad_B), &(raw->B), target_num_deg, target_den_deg);
  rat_poly_pad(&(ws->pad_C), &(raw->C), target_num_deg, target_den_deg);
  rat_poly_pad(&(ws->neg_B), &(raw->A), target_num_deg, target_den_deg);
  poly_frac_div(&(ws->out.A), &(ws->pad_A), &(ws->neg_B));
  poly_frac_div(&(ws->out.B), &(ws->pad_B), &(ws->neg_B));
  poly_frac_div(&(ws->out.C), &(ws->pad_C), &(ws->neg_B));
  return;
}

static int line_max_int(int a, int b)
/*@ Require INT_MIN <= a && a <= INT_MAX &&
            INT_MIN <= b && b <= INT_MAX && emp
    Ensure __return == line_max_Z(a, b) &&
           INT_MIN <= __return && __return <= INT_MAX && emp
*/
{
  return a < b ? b : a;
}

static void line_rat_poly_pad_pair(struct rat_poly_binary_workspace *ws,
                                    struct rat_poly *a,
                                    struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         a_num a_den b_num b_den
         an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            INT_MIN <= an && an <= INT_MAX &&
            INT_MIN <= am && am <= INT_MAX &&
            INT_MIN <= bn && bn <= INT_MAX &&
            INT_MIN <= bm && bm <= INT_MAX &&
            rat_poly_pad_call_ready_Z
              (la_num, la_den, an, am,
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            rat_poly_pad_call_ready_Z
              (lb_num, lb_den, bn, bm,
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               line_max_Z(an, bn), line_max_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               line_max_Z(an, bn), line_max_Z(am, bm)) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, an) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, am) *
            IntArray::full(a_num, an, la_num) *
            IntArray::full(a_den, am, la_den) *
            store(&(b->num), int*, b_num) *
            store(&(b->num_deg), int, bn) *
            store(&(b->den), int*, b_den) *
            store(&(b->den_deg), int, bm) *
            IntArray::full(b_num, bn, lb_num) *
            IntArray::full(b_den, bm, lb_den)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm))) &&
           rat_poly_pad_spec_R
             (lb_num, lb_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm))) &&
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm))) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm))) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
*/
{
  int target_num_deg = line_max_int(a->num_deg, b->num_deg);
  int target_den_deg = line_max_int(a->den_deg, b->den_deg);

  /*@ Assert ws == ws@pre && a == a@pre && b == b@pre &&
             ws@pre != 0 && a@pre != 0 && b@pre != 0 &&
             &(ws@pre->lhs) != 0 && &(ws@pre->rhs) != 0 &&
             target_num_deg == line_max_Z(an, bn) &&
             target_den_deg == line_max_Z(am, bm) &&
             rat_poly_pad_call_ready_Z
               (la_num, la_den, an, am,
                target_num_deg, target_den_deg) &&
             rat_poly_pad_call_ready_Z
               (lb_num, lb_den, bn, bm,
                target_num_deg, target_den_deg) &&
             rat_poly_store_undef_Z
               (&(ws->lhs), lhs_num, lhs_den,
                old_lhs_num_deg, old_lhs_den_deg,
                target_num_deg, target_den_deg) *
             rat_poly_store_undef_Z
               (&(ws->rhs), rhs_num, rhs_den,
                old_rhs_num_deg, old_rhs_den_deg,
                target_num_deg, target_den_deg) *
             rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
             rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
  */
  rat_poly_pad(&(ws->lhs), a, target_num_deg, target_den_deg);
  rat_poly_pad(&(ws->rhs), b, target_num_deg, target_den_deg);
  /*@ Assert rat_poly_pad_spec_R
               (la_num, la_den,
                line_max_Z(an, bn), line_max_Z(am, bm),
                poly_pad_Z(la_num, line_max_Z(an, bn)),
                poly_pad_Z(la_den, line_max_Z(am, bm))) &&
             rat_poly_pad_spec_R
               (lb_num, lb_den,
                line_max_Z(an, bn), line_max_Z(am, bm),
                poly_pad_Z(lb_num, line_max_Z(an, bn)),
                poly_pad_Z(lb_den, line_max_Z(am, bm))) &&
             rat_poly_store_Z
               (&(ws@pre->lhs), lhs_num, lhs_den,
                line_max_Z(an, bn), line_max_Z(am, bm),
                poly_pad_Z(la_num, line_max_Z(an, bn)),
                poly_pad_Z(la_den, line_max_Z(am, bm))) *
             rat_poly_store_Z
               (&(ws@pre->rhs), rhs_num, rhs_den,
                line_max_Z(an, bn), line_max_Z(am, bm),
                poly_pad_Z(lb_num, line_max_Z(an, bn)),
                poly_pad_Z(lb_den, line_max_Z(am, bm))) *
             store(&target_num_deg, int, target_num_deg) *
             store(&target_den_deg, int, target_den_deg) *
             store(&ws, struct rat_poly_binary_workspace*, ws@pre) *
             store(&a, struct rat_poly*, a@pre) *
             store(&b, struct rat_poly*, b@pre) *
             rat_poly_store_Z(a@pre, a_num, a_den, an, am, la_num, la_den) *
             rat_poly_store_Z(b@pre, b_num, b_den, bn, bm, lb_num, lb_den)
  */
  return;
}

static void line_rat_poly_add_general(struct rat_poly_binary_workspace *ws,
                                      struct rat_poly *out,
                                      struct rat_poly *a,
                                      struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den sub_tmp1 sub_tmp2
         an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            INT_MIN <= an && an <= INT_MAX &&
            INT_MIN <= am && am <= INT_MAX &&
            INT_MIN <= bn && bn <= INT_MAX &&
            INT_MIN <= bm && bm <= INT_MAX &&
            rat_poly_pad_call_ready_Z
              (la_num, la_den, an, am,
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            rat_poly_pad_call_ready_Z
              (lb_num, lb_den, bn, bm,
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            poly_frac_add_call_ready_Z
              (poly_pad_Z(la_num, line_max_Z(an, bn)),
               poly_pad_Z(la_den, line_max_Z(am, bm)),
               poly_pad_Z(lb_num, line_max_Z(an, bn)),
               poly_pad_Z(lb_den, line_max_Z(am, bm)),
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               line_max_Z(an, bn), line_max_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               line_max_Z(an, bn), line_max_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               line_max_Z(an, bn) + line_max_Z(am, bm) - 1,
               line_max_Z(am, bm) + line_max_Z(am, bm) - 1) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, an) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, am) *
            IntArray::full(a_num, an, la_num) *
            IntArray::full(a_den, am, la_den) *
            store(&(b->num), int*, b_num) *
            store(&(b->num_deg), int, bn) *
            store(&(b->den), int*, b_den) *
            store(&(b->den_deg), int, bm) *
            IntArray::full(b_num, bn, lb_num) *
            IntArray::full(b_den, bm, lb_den) *
            store(&(ws->sub_tmp1), int*, sub_tmp1) *
            store(&(ws->sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full
              (sub_tmp1, line_max_Z(an, bn) + line_max_Z(am, bm) - 1) *
            IntArray::undef_full
              (sub_tmp2, line_max_Z(an, bn) + line_max_Z(am, bm) - 1)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm))) &&
           rat_poly_pad_spec_R
             (lb_num, lb_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm))) &&
           poly_frac_add_spec_R
             (poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm)),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm)),
              poly_frac_add_num_Z
                (poly_pad_Z(la_num, line_max_Z(an, bn)),
                 poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_num, line_max_Z(an, bn)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm))),
              poly_frac_add_den_Z
                (poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm)))) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              line_max_Z(an, bn) + line_max_Z(am, bm) - 1,
              line_max_Z(am, bm) + line_max_Z(am, bm) - 1,
              poly_frac_add_num_Z
                (poly_pad_Z(la_num, line_max_Z(an, bn)),
                 poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_num, line_max_Z(an, bn)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm))),
              poly_frac_add_den_Z
                (poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm)))) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm))) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm))) *
           store(&(ws->sub_tmp1), int*, sub_tmp1) *
           store(&(ws->sub_tmp2), int*, sub_tmp2) *
           IntArray::full
             (sub_tmp1, line_max_Z(an, bn) + line_max_Z(am, bm) - 1,
              poly_mul_Z
                (poly_pad_Z(la_num, line_max_Z(an, bn)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm)))) *
           IntArray::full
             (sub_tmp2, line_max_Z(an, bn) + line_max_Z(am, bm) - 1,
              poly_mul_Z
                (poly_pad_Z(lb_num, line_max_Z(an, bn)),
                 poly_pad_Z(la_den, line_max_Z(am, bm))))
*/
{
  line_rat_poly_pad_pair(ws, a, b);
  poly_frac_add(out, ws->sub_tmp1, ws->sub_tmp2, &(ws->lhs), &(ws->rhs));
}

static void line_rat_poly_sub_general(struct rat_poly_binary_workspace *ws,
                                      struct rat_poly *out,
                                      struct rat_poly *a,
                                      struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den sub_tmp1 sub_tmp2
         an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            INT_MIN <= an && an <= INT_MAX &&
            INT_MIN <= am && am <= INT_MAX &&
            INT_MIN <= bn && bn <= INT_MAX &&
            INT_MIN <= bm && bm <= INT_MAX &&
            rat_poly_pad_call_ready_Z
              (la_num, la_den, an, am,
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            rat_poly_pad_call_ready_Z
              (lb_num, lb_den, bn, bm,
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            poly_frac_sub_call_ready_Z
              (poly_pad_Z(la_num, line_max_Z(an, bn)),
               poly_pad_Z(la_den, line_max_Z(am, bm)),
               poly_pad_Z(lb_num, line_max_Z(an, bn)),
               poly_pad_Z(lb_den, line_max_Z(am, bm)),
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               line_max_Z(an, bn), line_max_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               line_max_Z(an, bn), line_max_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               line_max_Z(an, bn) + line_max_Z(am, bm) - 1,
               line_max_Z(am, bm) + line_max_Z(am, bm) - 1) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, an) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, am) *
            IntArray::full(a_num, an, la_num) *
            IntArray::full(a_den, am, la_den) *
            store(&(b->num), int*, b_num) *
            store(&(b->num_deg), int, bn) *
            store(&(b->den), int*, b_den) *
            store(&(b->den_deg), int, bm) *
            IntArray::full(b_num, bn, lb_num) *
            IntArray::full(b_den, bm, lb_den) *
            store(&(ws->sub_tmp1), int*, sub_tmp1) *
            store(&(ws->sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full
              (sub_tmp1, line_max_Z(an, bn) + line_max_Z(am, bm) - 1) *
            IntArray::undef_full
              (sub_tmp2, line_max_Z(an, bn) + line_max_Z(am, bm) - 1)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm))) &&
           rat_poly_pad_spec_R
             (lb_num, lb_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm))) &&
           poly_frac_sub_spec_R
             (poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm)),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm)),
              poly_frac_sub_num_Z
                (poly_pad_Z(la_num, line_max_Z(an, bn)),
                 poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_num, line_max_Z(an, bn)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm))),
              poly_frac_sub_den_Z
                (poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm)))) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              line_max_Z(an, bn) + line_max_Z(am, bm) - 1,
              line_max_Z(am, bm) + line_max_Z(am, bm) - 1,
              poly_frac_sub_num_Z
                (poly_pad_Z(la_num, line_max_Z(an, bn)),
                 poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_num, line_max_Z(an, bn)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm))),
              poly_frac_sub_den_Z
                (poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm)))) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm))) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm))) *
           store(&(ws->sub_tmp1), int*, sub_tmp1) *
           store(&(ws->sub_tmp2), int*, sub_tmp2) *
           IntArray::full
             (sub_tmp1, line_max_Z(an, bn) + line_max_Z(am, bm) - 1,
              poly_mul_Z
                (poly_pad_Z(la_num, line_max_Z(an, bn)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm)))) *
           IntArray::full
             (sub_tmp2, line_max_Z(an, bn) + line_max_Z(am, bm) - 1,
              poly_mul_Z
                (poly_pad_Z(lb_num, line_max_Z(an, bn)),
                 poly_pad_Z(la_den, line_max_Z(am, bm))))
*/
{
  line_rat_poly_pad_pair(ws, a, b);
  poly_frac_sub(out, ws->sub_tmp1, ws->sub_tmp2, &(ws->lhs), &(ws->rhs));
}

static void line_rat_poly_mul_general(struct rat_poly_binary_workspace *ws,
                                      struct rat_poly *out,
                                      struct rat_poly *a,
                                      struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den
         an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            INT_MIN <= an && an <= INT_MAX &&
            INT_MIN <= am && am <= INT_MAX &&
            INT_MIN <= bn && bn <= INT_MAX &&
            INT_MIN <= bm && bm <= INT_MAX &&
            rat_poly_pad_call_ready_Z
              (la_num, la_den, an, am,
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            rat_poly_pad_call_ready_Z
              (lb_num, lb_den, bn, bm,
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            poly_frac_mul_call_ready_Z
              (poly_pad_Z(la_num, line_max_Z(an, bn)),
               poly_pad_Z(la_den, line_max_Z(am, bm)),
               poly_pad_Z(lb_num, line_max_Z(an, bn)),
               poly_pad_Z(lb_den, line_max_Z(am, bm)),
               line_max_Z(an, bn), line_max_Z(am, bm)) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               line_max_Z(an, bn), line_max_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               line_max_Z(an, bn), line_max_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               line_max_Z(an, bn) + line_max_Z(an, bn) - 1,
               line_max_Z(am, bm) + line_max_Z(am, bm) - 1) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, an) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, am) *
            IntArray::full(a_num, an, la_num) *
            IntArray::full(a_den, am, la_den) *
            store(&(b->num), int*, b_num) *
            store(&(b->num_deg), int, bn) *
            store(&(b->den), int*, b_den) *
            store(&(b->den_deg), int, bm) *
            IntArray::full(b_num, bn, lb_num) *
            IntArray::full(b_den, bm, lb_den)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm))) &&
           rat_poly_pad_spec_R
             (lb_num, lb_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm))) &&
           poly_frac_mul_spec_R
             (poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm)),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm)),
              poly_frac_mul_num_Z
                (poly_pad_Z(la_num, line_max_Z(an, bn)),
                 poly_pad_Z(lb_num, line_max_Z(an, bn))),
              poly_frac_mul_den_Z
                (poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm)))) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              line_max_Z(an, bn) + line_max_Z(an, bn) - 1,
              line_max_Z(am, bm) + line_max_Z(am, bm) - 1,
              poly_frac_mul_num_Z
                (poly_pad_Z(la_num, line_max_Z(an, bn)),
                 poly_pad_Z(lb_num, line_max_Z(an, bn))),
              poly_frac_mul_den_Z
                (poly_pad_Z(la_den, line_max_Z(am, bm)),
                 poly_pad_Z(lb_den, line_max_Z(am, bm)))) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(la_num, line_max_Z(an, bn)),
              poly_pad_Z(la_den, line_max_Z(am, bm))) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              line_max_Z(an, bn), line_max_Z(am, bm),
              poly_pad_Z(lb_num, line_max_Z(an, bn)),
              poly_pad_Z(lb_den, line_max_Z(am, bm)))
*/
{
  line_rat_poly_pad_pair(ws, a, b);
  poly_frac_mul(out, &(ws->lhs), &(ws->rhs));
}

/*
 * Build the line through point parallel to base.
 *
 * The new normal vector is the same as base: (A, B).
 */
void rat_line_through_point_parallel_impl(struct rat_line_through_point_angle_workspace *ws,
                                          struct rat_line *base,
                                          struct rat_point *point,
                                          int n, int m)
/*@ With out_A_num out_A_den old_out_A_num_deg old_out_A_den_deg
         out_B_num out_B_den old_out_B_num_deg old_out_B_den_deg
         out_C_num out_C_den old_out_C_num_deg old_out_C_den_deg
         ax_num ax_den old_ax_num_deg old_ax_den_deg
         by_num by_den old_by_num_deg old_by_den_deg
         ax_plus_by_num ax_plus_by_den old_ax_plus_by_num_deg old_ax_plus_by_den_deg
         base_A_num base_A_den base_B_num base_B_den base_C_num base_C_den
         point_x_num point_x_den point_y_num point_y_den
         sub_tmp1 sub_tmp2
         la_num la_den lb_num lb_den lc_num lc_den
         lpx_num lpx_den lpy_num lpy_den
    Require ws != 0 && base != 0 && point != 0 &&
            &(ws->out.A) != 0 && &(ws->out.B) != 0 && &(ws->out.C) != 0 &&
            &(ws->ax) != 0 && &(ws->b_y) != 0 && &(ws->ax_plus_by) != 0 &&
            &(base->A) != 0 && &(base->B) != 0 && &(base->C) != 0 &&
            &(point->x) != 0 && &(point->y) != 0 &&
            sub_tmp1 != 0 && sub_tmp2 != 0 &&
            rat_poly_pad_call_ready_Z(la_num, la_den, n, m, n, m) &&
            rat_poly_pad_call_ready_Z(lb_num, lb_den, n, m, n, m) &&
            poly_frac_mul_call_ready_Z
              (la_num, la_den, lpx_num, lpx_den, n, m) &&
            poly_frac_mul_call_ready_Z
              (lb_num, lb_den, lpy_num, lpy_den, n, m) &&
            poly_frac_add_call_ready_Z
              (poly_frac_mul_num_Z(la_num, lpx_num),
               poly_frac_mul_den_Z(la_den, lpx_den),
               poly_frac_mul_num_Z(lb_num, lpy_num),
               poly_frac_mul_den_Z(lb_den, lpy_den),
               n + n - 1, m + m - 1) &&
            rat_poly_neg_call_ready_Z
              (poly_frac_add_num_Z
                 (poly_frac_mul_num_Z(la_num, lpx_num),
                  poly_frac_mul_den_Z(la_den, lpx_den),
                  poly_frac_mul_num_Z(lb_num, lpy_num),
                  poly_frac_mul_den_Z(lb_den, lpy_den)),
               poly_frac_add_den_Z
                 (poly_frac_mul_den_Z(la_den, lpx_den),
                  poly_frac_mul_den_Z(lb_den, lpy_den)),
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) &&
            rat_poly_store_undef_Z
              (&(ws->out.A), out_A_num, out_A_den,
               old_out_A_num_deg, old_out_A_den_deg, n, m) *
            rat_poly_store_undef_Z
              (&(ws->out.B), out_B_num, out_B_den,
               old_out_B_num_deg, old_out_B_den_deg, n, m) *
            rat_poly_store_undef_Z
              (&(ws->out.C), out_C_num, out_C_den,
               old_out_C_num_deg, old_out_C_den_deg,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z
              (&(ws->ax), ax_num, ax_den,
               old_ax_num_deg, old_ax_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z
              (&(ws->b_y), by_num, by_den,
               old_by_num_deg, old_by_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z
              (&(ws->ax_plus_by), ax_plus_by_num, ax_plus_by_den,
               old_ax_plus_by_num_deg, old_ax_plus_by_den_deg,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) *
            store(&(ws->op_ws.sub_tmp1), int*, sub_tmp1) *
            store(&(ws->op_ws.sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full(sub_tmp1, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full(sub_tmp2, (n + n - 1) + (m + m - 1) - 1) *
            rat_poly_store_Z
              (&(base->A), base_A_num, base_A_den,
               n, m, la_num, la_den) *
            rat_poly_store_Z
              (&(base->B), base_B_num, base_B_den,
               n, m, lb_num, lb_den) *
            rat_poly_store_Z
              (&(base->C), base_C_num, base_C_den,
               n, m, lc_num, lc_den) *
            rat_poly_store_Z
              (&(point->x), point_x_num, point_x_den,
               n, m, lpx_num, lpx_den) *
            rat_poly_store_Z
              (&(point->y), point_y_num, point_y_den,
               n, m, lpy_num, lpy_den)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den, n, m,
              poly_pad_Z(la_num, n), poly_pad_Z(la_den, m)) &&
           rat_poly_pad_spec_R
             (lb_num, lb_den, n, m,
              poly_pad_Z(lb_num, n), poly_pad_Z(lb_den, m)) &&
           poly_frac_mul_spec_R
             (la_num, la_den, lpx_num, lpx_den,
              poly_frac_mul_num_Z(la_num, lpx_num),
              poly_frac_mul_den_Z(la_den, lpx_den)) &&
           poly_frac_mul_spec_R
             (lb_num, lb_den, lpy_num, lpy_den,
              poly_frac_mul_num_Z(lb_num, lpy_num),
              poly_frac_mul_den_Z(lb_den, lpy_den)) &&
           poly_frac_add_spec_R
             (poly_frac_mul_num_Z(la_num, lpx_num),
              poly_frac_mul_den_Z(la_den, lpx_den),
              poly_frac_mul_num_Z(lb_num, lpy_num),
              poly_frac_mul_den_Z(lb_den, lpy_den),
              poly_frac_add_num_Z
                (poly_frac_mul_num_Z(la_num, lpx_num),
                 poly_frac_mul_den_Z(la_den, lpx_den),
                 poly_frac_mul_num_Z(lb_num, lpy_num),
                 poly_frac_mul_den_Z(lb_den, lpy_den)),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(la_den, lpx_den),
                 poly_frac_mul_den_Z(lb_den, lpy_den))) &&
           rat_poly_neg_spec_R
             (poly_frac_add_num_Z
                (poly_frac_mul_num_Z(la_num, lpx_num),
                 poly_frac_mul_den_Z(la_den, lpx_den),
                 poly_frac_mul_num_Z(lb_num, lpy_num),
                 poly_frac_mul_den_Z(lb_den, lpy_den)),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(la_den, lpx_den),
                 poly_frac_mul_den_Z(lb_den, lpy_den)),
              poly_neg_Z
                (poly_frac_add_num_Z
                   (poly_frac_mul_num_Z(la_num, lpx_num),
                    poly_frac_mul_den_Z(la_den, lpx_den),
                    poly_frac_mul_num_Z(lb_num, lpy_num),
                    poly_frac_mul_den_Z(lb_den, lpy_den))),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(la_den, lpx_den),
                 poly_frac_mul_den_Z(lb_den, lpy_den))) &&
           rat_poly_store_Z
             (&(ws->out.A), out_A_num, out_A_den, n, m,
              poly_pad_Z(la_num, n), poly_pad_Z(la_den, m)) *
           rat_poly_store_Z
             (&(ws->out.B), out_B_num, out_B_den, n, m,
              poly_pad_Z(lb_num, n), poly_pad_Z(lb_den, m)) *
           rat_poly_store_Z
              (&(ws->out.C), out_C_num, out_C_den,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1,
              poly_neg_Z
                (poly_frac_add_num_Z
                   (poly_frac_mul_num_Z(la_num, lpx_num),
                    poly_frac_mul_den_Z(la_den, lpx_den),
                    poly_frac_mul_num_Z(lb_num, lpy_num),
                    poly_frac_mul_den_Z(lb_den, lpy_den))),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(la_den, lpx_den),
                 poly_frac_mul_den_Z(lb_den, lpy_den))) *
           rat_poly_store_Z
             (&(ws->ax), ax_num, ax_den, n + n - 1, m + m - 1,
              poly_frac_mul_num_Z(la_num, lpx_num),
              poly_frac_mul_den_Z(la_den, lpx_den)) *
           rat_poly_store_Z
             (&(ws->b_y), by_num, by_den, n + n - 1, m + m - 1,
              poly_frac_mul_num_Z(lb_num, lpy_num),
              poly_frac_mul_den_Z(lb_den, lpy_den)) *
           rat_poly_store_Z
              (&(ws->ax_plus_by), ax_plus_by_num, ax_plus_by_den,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1,
              poly_frac_add_num_Z
                (poly_frac_mul_num_Z(la_num, lpx_num),
                 poly_frac_mul_den_Z(la_den, lpx_den),
                 poly_frac_mul_num_Z(lb_num, lpy_num),
                 poly_frac_mul_den_Z(lb_den, lpy_den)),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(la_den, lpx_den),
                 poly_frac_mul_den_Z(lb_den, lpy_den))) *
           store(&(ws->op_ws.sub_tmp1), int*, sub_tmp1) *
           store(&(ws->op_ws.sub_tmp2), int*, sub_tmp2) *
           IntArray::full
             (sub_tmp1, (n + n - 1) + (m + m - 1) - 1,
              poly_mul_Z
                (poly_frac_mul_num_Z(la_num, lpx_num),
                 poly_frac_mul_den_Z(lb_den, lpy_den))) *
           IntArray::full
             (sub_tmp2, (n + n - 1) + (m + m - 1) - 1,
              poly_mul_Z
                (poly_frac_mul_num_Z(lb_num, lpy_num),
                 poly_frac_mul_den_Z(la_den, lpx_den))) *
           rat_poly_store_Z
             (&(base->A), base_A_num, base_A_den,
              n, m, la_num, la_den) *
           rat_poly_store_Z
             (&(base->B), base_B_num, base_B_den,
              n, m, lb_num, lb_den) *
           rat_poly_store_Z
             (&(base->C), base_C_num, base_C_den,
              n, m, lc_num, lc_den) *
           rat_poly_store_Z
             (&(point->x), point_x_num, point_x_den,
              n, m, lpx_num, lpx_den) *
           rat_poly_store_Z
             (&(point->y), point_y_num, point_y_den,
              n, m, lpy_num, lpy_den)
*/
{
  poly_frac_mul(&(ws->ax), &(base->A), &(point->x));
  poly_frac_mul(&(ws->b_y), &(base->B), &(point->y));
  poly_frac_add(&(ws->ax_plus_by), ws->op_ws.sub_tmp1, ws->op_ws.sub_tmp2,
                &(ws->ax), &(ws->b_y));
  rat_poly_neg(&(ws->out.C), &(ws->ax_plus_by));
  rat_poly_pad(&(ws->out.A), &(base->A), n, m);
  rat_poly_pad(&(ws->out.B), &(base->B), n, m);
  return;
}

/*
 * Build the line through point perpendicular to base.
 *
 * If base has normal vector (A, B), a perpendicular line has normal
 * vector (-B, A).
 */
void rat_line_through_point_perpendicular_impl(struct rat_line_through_point_angle_workspace *ws,
                                               struct rat_line *base,
                                               struct rat_point *point,
                                               int n, int m)
/*@ With out_A_num out_A_den old_out_A_num_deg old_out_A_den_deg
         out_B_num out_B_den old_out_B_num_deg old_out_B_den_deg
         out_C_num out_C_den old_out_C_num_deg old_out_C_den_deg
         det_oriented_num det_oriented_den old_det_oriented_num_deg old_det_oriented_den_deg
         ax_num ax_den old_ax_num_deg old_ax_den_deg
         by_num by_den old_by_num_deg old_by_den_deg
         ax_plus_by_num ax_plus_by_den old_ax_plus_by_num_deg old_ax_plus_by_den_deg
         base_A_num base_A_den base_B_num base_B_den base_C_num base_C_den
         point_x_num point_x_den point_y_num point_y_den
         sub_tmp1 sub_tmp2
         la_num la_den lb_num lb_den lc_num lc_den
         lpx_num lpx_den lpy_num lpy_den
    Require ws != 0 && base != 0 && point != 0 &&
            &(ws->out.A) != 0 && &(ws->out.B) != 0 && &(ws->out.C) != 0 &&
            &(ws->det_oriented) != 0 &&
            &(ws->ax) != 0 && &(ws->b_y) != 0 && &(ws->ax_plus_by) != 0 &&
            &(base->A) != 0 && &(base->B) != 0 && &(base->C) != 0 &&
            &(point->x) != 0 && &(point->y) != 0 &&
            sub_tmp1 != 0 && sub_tmp2 != 0 &&
            rat_poly_neg_call_ready_Z(lb_num, lb_den, n, m) &&
            rat_poly_pad_call_ready_Z(la_num, la_den, n, m, n, m) &&
            poly_frac_mul_call_ready_Z
              (poly_neg_Z(lb_num), lb_den, lpx_num, lpx_den, n, m) &&
            poly_frac_mul_call_ready_Z
              (la_num, la_den, lpy_num, lpy_den, n, m) &&
            poly_frac_add_call_ready_Z
              (poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
               poly_frac_mul_den_Z(lb_den, lpx_den),
               poly_frac_mul_num_Z(la_num, lpy_num),
               poly_frac_mul_den_Z(la_den, lpy_den),
               n + n - 1, m + m - 1) &&
            rat_poly_neg_call_ready_Z
              (poly_frac_add_num_Z
                 (poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
                  poly_frac_mul_den_Z(lb_den, lpx_den),
                  poly_frac_mul_num_Z(la_num, lpy_num),
                  poly_frac_mul_den_Z(la_den, lpy_den)),
               poly_frac_add_den_Z
                 (poly_frac_mul_den_Z(lb_den, lpx_den),
                  poly_frac_mul_den_Z(la_den, lpy_den)),
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) &&
            rat_poly_store_undef_Z
              (&(ws->out.A), out_A_num, out_A_den,
               old_out_A_num_deg, old_out_A_den_deg, n, m) *
            rat_poly_store_undef_Z
              (&(ws->out.B), out_B_num, out_B_den,
               old_out_B_num_deg, old_out_B_den_deg, n, m) *
            rat_poly_store_undef_Z
              (&(ws->out.C), out_C_num, out_C_den,
               old_out_C_num_deg, old_out_C_den_deg,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z
              (&(ws->det_oriented), det_oriented_num, det_oriented_den,
               old_det_oriented_num_deg, old_det_oriented_den_deg, n, m) *
            rat_poly_store_undef_Z
              (&(ws->ax), ax_num, ax_den,
               old_ax_num_deg, old_ax_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z
              (&(ws->b_y), by_num, by_den,
               old_by_num_deg, old_by_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z
              (&(ws->ax_plus_by), ax_plus_by_num, ax_plus_by_den,
               old_ax_plus_by_num_deg, old_ax_plus_by_den_deg,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) *
            store(&(ws->op_ws.sub_tmp1), int*, sub_tmp1) *
            store(&(ws->op_ws.sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full(sub_tmp1, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full(sub_tmp2, (n + n - 1) + (m + m - 1) - 1) *
            rat_poly_store_Z
              (&(base->A), base_A_num, base_A_den,
               n, m, la_num, la_den) *
            rat_poly_store_Z
              (&(base->B), base_B_num, base_B_den,
               n, m, lb_num, lb_den) *
            rat_poly_store_Z
              (&(base->C), base_C_num, base_C_den,
               n, m, lc_num, lc_den) *
            rat_poly_store_Z
              (&(point->x), point_x_num, point_x_den,
               n, m, lpx_num, lpx_den) *
            rat_poly_store_Z
              (&(point->y), point_y_num, point_y_den,
               n, m, lpy_num, lpy_den)
    Ensure rat_poly_neg_spec_R(lb_num, lb_den, poly_neg_Z(lb_num), lb_den) &&
           rat_poly_pad_spec_R
             (la_num, la_den, n, m,
              poly_pad_Z(la_num, n), poly_pad_Z(la_den, m)) &&
           poly_frac_mul_spec_R
             (poly_neg_Z(lb_num), lb_den, lpx_num, lpx_den,
              poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
              poly_frac_mul_den_Z(lb_den, lpx_den)) &&
           poly_frac_mul_spec_R
             (la_num, la_den, lpy_num, lpy_den,
              poly_frac_mul_num_Z(la_num, lpy_num),
              poly_frac_mul_den_Z(la_den, lpy_den)) &&
           poly_frac_add_spec_R
             (poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
              poly_frac_mul_den_Z(lb_den, lpx_den),
              poly_frac_mul_num_Z(la_num, lpy_num),
              poly_frac_mul_den_Z(la_den, lpy_den),
              poly_frac_add_num_Z
                (poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
                 poly_frac_mul_den_Z(lb_den, lpx_den),
                 poly_frac_mul_num_Z(la_num, lpy_num),
                 poly_frac_mul_den_Z(la_den, lpy_den)),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(lb_den, lpx_den),
                 poly_frac_mul_den_Z(la_den, lpy_den))) &&
           rat_poly_neg_spec_R
             (poly_frac_add_num_Z
                (poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
                 poly_frac_mul_den_Z(lb_den, lpx_den),
                 poly_frac_mul_num_Z(la_num, lpy_num),
                 poly_frac_mul_den_Z(la_den, lpy_den)),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(lb_den, lpx_den),
                 poly_frac_mul_den_Z(la_den, lpy_den)),
              poly_neg_Z
                (poly_frac_add_num_Z
                   (poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
                    poly_frac_mul_den_Z(lb_den, lpx_den),
                    poly_frac_mul_num_Z(la_num, lpy_num),
                    poly_frac_mul_den_Z(la_den, lpy_den))),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(lb_den, lpx_den),
                 poly_frac_mul_den_Z(la_den, lpy_den))) &&
           rat_poly_store_Z
             (&(ws->out.A), out_A_num, out_A_den, n, m,
              poly_neg_Z(lb_num), lb_den) *
           rat_poly_store_Z
             (&(ws->out.B), out_B_num, out_B_den, n, m,
              poly_pad_Z(la_num, n), poly_pad_Z(la_den, m)) *
            rat_poly_store_Z
              (&(ws->out.C), out_C_num, out_C_den,
              (n + n - 1) + (m + m - 1) - 1,
              (m + m - 1) + (m + m - 1) - 1,
              poly_neg_Z
                (poly_frac_add_num_Z
                   (poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
                    poly_frac_mul_den_Z(lb_den, lpx_den),
                    poly_frac_mul_num_Z(la_num, lpy_num),
                    poly_frac_mul_den_Z(la_den, lpy_den))),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(lb_den, lpx_den),
                 poly_frac_mul_den_Z(la_den, lpy_den))) *
           rat_poly_store_Z
             (&(ws->det_oriented), det_oriented_num, det_oriented_den,
              n, m, poly_neg_Z(lb_num), lb_den) *
           rat_poly_store_Z
             (&(ws->ax), ax_num, ax_den, n + n - 1, m + m - 1,
              poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
              poly_frac_mul_den_Z(lb_den, lpx_den)) *
            rat_poly_store_Z
              (&(ws->b_y), by_num, by_den, n + n - 1, m + m - 1,
              poly_frac_mul_num_Z(la_num, lpy_num),
              poly_frac_mul_den_Z(la_den, lpy_den)) *
            rat_poly_store_Z
              (&(ws->ax_plus_by), ax_plus_by_num, ax_plus_by_den,
              (n + n - 1) + (m + m - 1) - 1,
              (m + m - 1) + (m + m - 1) - 1,
              poly_frac_add_num_Z
                (poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
                 poly_frac_mul_den_Z(lb_den, lpx_den),
                 poly_frac_mul_num_Z(la_num, lpy_num),
                 poly_frac_mul_den_Z(la_den, lpy_den)),
              poly_frac_add_den_Z
                (poly_frac_mul_den_Z(lb_den, lpx_den),
                 poly_frac_mul_den_Z(la_den, lpy_den))) *
           store(&(ws->op_ws.sub_tmp1), int*, sub_tmp1) *
           store(&(ws->op_ws.sub_tmp2), int*, sub_tmp2) *
           IntArray::full
             (sub_tmp1, (n + n - 1) + (m + m - 1) - 1,
              poly_mul_Z
                (poly_frac_mul_num_Z(poly_neg_Z(lb_num), lpx_num),
                 poly_frac_mul_den_Z(la_den, lpy_den))) *
           IntArray::full
             (sub_tmp2, (n + n - 1) + (m + m - 1) - 1,
              poly_mul_Z
                (poly_frac_mul_num_Z(la_num, lpy_num),
                 poly_frac_mul_den_Z(lb_den, lpx_den))) *
           rat_poly_store_Z
             (&(base->A), base_A_num, base_A_den,
              n, m, la_num, la_den) *
           rat_poly_store_Z
             (&(base->B), base_B_num, base_B_den,
              n, m, lb_num, lb_den) *
           rat_poly_store_Z
             (&(base->C), base_C_num, base_C_den,
              n, m, lc_num, lc_den) *
           rat_poly_store_Z
             (&(point->x), point_x_num, point_x_den,
              n, m, lpx_num, lpx_den) *
           rat_poly_store_Z
             (&(point->y), point_y_num, point_y_den,
              n, m, lpy_num, lpy_den)
*/
{
  rat_poly_neg(&(ws->det_oriented), &(base->B));
  poly_frac_mul(&(ws->ax), &(ws->det_oriented), &(point->x));
  poly_frac_mul(&(ws->b_y), &(base->A), &(point->y));
  poly_frac_add(&(ws->ax_plus_by), ws->op_ws.sub_tmp1, ws->op_ws.sub_tmp2,
                &(ws->ax), &(ws->b_y));
  rat_poly_neg(&(ws->out.C), &(ws->ax_plus_by));
  rat_poly_neg(&(ws->out.A), &(base->B));
  rat_poly_pad(&(ws->out.B), &(base->A), n, m);
  return;
}

/*
 * Build the line through point making a given oriented angle with base.
 *
 * Existing angle descriptors store (det, dot).  For the normal vector
 * n=(A,B) of base, positive orientation uses:
 *
 *   n' = dot*n + det*R(n) = (dot*A - det*B, det*A + dot*B).
 *
 * Negative orientation replaces det by -det.  The zero orientation value is
 * treated as positive so the C function remains total; callers that care
 * about orientation should pass a nonzero sign.
 */
void rat_line_through_point_angle_positive_impl(struct rat_line_through_point_angle_workspace *ws,
                                                struct rat_line *base,
                                                struct rat_point *point,
                                                struct rat_angle *angle,
                                                int n, int m)
/*@ With out_A_num out_A_den old_out_A_num_deg old_out_A_den_deg
         out_B_num out_B_den old_out_B_num_deg old_out_B_den_deg
         out_C_num out_C_den old_out_C_num_deg old_out_C_den_deg
         dot_A_num dot_A_den old_dot_A_num_deg old_dot_A_den_deg
         det_B_num det_B_den old_det_B_num_deg old_det_B_den_deg
         det_A_num det_A_den old_det_A_num_deg old_det_A_den_deg
         dot_B_num dot_B_den old_dot_B_num_deg old_dot_B_den_deg
         point_x_pad_num point_x_pad_den old_point_x_pad_num_deg old_point_x_pad_den_deg
         point_y_pad_num point_y_pad_den old_point_y_pad_num_deg old_point_y_pad_den_deg
         ax_num ax_den old_ax_num_deg old_ax_den_deg
         by_num by_den old_by_num_deg old_by_den_deg
         ax_plus_by_num ax_plus_by_den old_ax_plus_by_num_deg old_ax_plus_by_den_deg
         base_A_num base_A_den base_B_num base_B_den base_C_num base_C_den
         point_x_num point_x_den point_y_num point_y_den
         angle_det_num angle_det_den angle_dot_num angle_dot_den
         sub_tmp1 sub_tmp2 b_sub_tmp1 b_sub_tmp2 c_sub_tmp1 c_sub_tmp2
         la_num la_den lb_num lb_den lc_num lc_den
         lpx_num lpx_den lpy_num lpy_den
         ldet_num ldet_den ldot_num ldot_den
    Require ws != 0 && base != 0 && point != 0 && angle != 0 &&
            &(ws->out.A) != 0 && &(ws->out.B) != 0 && &(ws->out.C) != 0 &&
            &(ws->dot_A) != 0 && &(ws->det_B) != 0 &&
            &(ws->det_A) != 0 && &(ws->dot_B) != 0 &&
            &(ws->point_x_pad) != 0 && &(ws->point_y_pad) != 0 &&
            &(ws->ax) != 0 && &(ws->b_y) != 0 && &(ws->ax_plus_by) != 0 &&
            &(base->A) != 0 && &(base->B) != 0 && &(base->C) != 0 &&
            &(point->x) != 0 && &(point->y) != 0 &&
            &(angle->det) != 0 && &(angle->dot) != 0 &&
            sub_tmp1 != 0 && sub_tmp2 != 0 &&
            b_sub_tmp1 != 0 && b_sub_tmp2 != 0 &&
            c_sub_tmp1 != 0 && c_sub_tmp2 != 0 &&
            line_through_point_angle_positive_call_ready_Z
              (la_num, la_den, lb_num, lb_den,
               lpx_num, lpx_den, lpy_num, lpy_den,
               ldet_num, ldet_den, ldot_num, ldot_den, n, m) &&
            rat_poly_store_undef_Z
              (&(ws->out.A), out_A_num, out_A_den,
               old_out_A_num_deg, old_out_A_den_deg,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.B), out_B_num, out_B_den,
               old_out_B_num_deg, old_out_B_den_deg,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.C), out_C_num, out_C_den,
               old_out_C_num_deg, old_out_C_den_deg,
               (((n + n - 1) + (m + m - 1) - 1) +
                ((n + n - 1) + (m + m - 1) - 1) - 1) +
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) - 1,
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) +
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->dot_A), dot_A_num, dot_A_den,
              old_dot_A_num_deg, old_dot_A_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z(&(ws->det_B), det_B_num, det_B_den,
              old_det_B_num_deg, old_det_B_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z(&(ws->det_A), det_A_num, det_A_den,
              old_det_A_num_deg, old_det_A_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z(&(ws->dot_B), dot_B_num, dot_B_den,
              old_dot_B_num_deg, old_dot_B_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z(&(ws->point_x_pad), point_x_pad_num, point_x_pad_den,
              old_point_x_pad_num_deg, old_point_x_pad_den_deg,
              (n + n - 1) + (m + m - 1) - 1,
              (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->point_y_pad), point_y_pad_num, point_y_pad_den,
              old_point_y_pad_num_deg, old_point_y_pad_den_deg,
              (n + n - 1) + (m + m - 1) - 1,
              (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->ax), ax_num, ax_den,
              old_ax_num_deg, old_ax_den_deg,
              ((n + n - 1) + (m + m - 1) - 1) +
              ((n + n - 1) + (m + m - 1) - 1) - 1,
              ((m + m - 1) + (m + m - 1) - 1) +
              ((m + m - 1) + (m + m - 1) - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->b_y), by_num, by_den,
              old_by_num_deg, old_by_den_deg,
              ((n + n - 1) + (m + m - 1) - 1) +
              ((n + n - 1) + (m + m - 1) - 1) - 1,
              ((m + m - 1) + (m + m - 1) - 1) +
              ((m + m - 1) + (m + m - 1) - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->ax_plus_by), ax_plus_by_num, ax_plus_by_den,
              old_ax_plus_by_num_deg, old_ax_plus_by_den_deg,
              (((n + n - 1) + (m + m - 1) - 1) +
               ((n + n - 1) + (m + m - 1) - 1) - 1) +
              (((m + m - 1) + (m + m - 1) - 1) +
               ((m + m - 1) + (m + m - 1) - 1) - 1) - 1,
              (((m + m - 1) + (m + m - 1) - 1) +
               ((m + m - 1) + (m + m - 1) - 1) - 1) +
              (((m + m - 1) + (m + m - 1) - 1) +
               ((m + m - 1) + (m + m - 1) - 1) - 1) - 1) *
            store(&(ws->op_ws.sub_tmp1), int*, sub_tmp1) *
            store(&(ws->op_ws.sub_tmp2), int*, sub_tmp2) *
            store(&(ws->b_sub_tmp1), int*, b_sub_tmp1) *
            store(&(ws->b_sub_tmp2), int*, b_sub_tmp2) *
            store(&(ws->c_sub_tmp1), int*, c_sub_tmp1) *
            store(&(ws->c_sub_tmp2), int*, c_sub_tmp2) *
            IntArray::undef_full(sub_tmp1, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full(sub_tmp2, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full(b_sub_tmp1, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full(b_sub_tmp2, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full
              (c_sub_tmp1,
               (((n + n - 1) + (m + m - 1) - 1) +
                ((n + n - 1) + (m + m - 1) - 1) - 1) +
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) - 1) *
            IntArray::undef_full
              (c_sub_tmp2,
               (((n + n - 1) + (m + m - 1) - 1) +
                ((n + n - 1) + (m + m - 1) - 1) - 1) +
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) - 1) *
            rat_poly_store_Z(&(base->A), base_A_num, base_A_den, n, m, la_num, la_den) *
            rat_poly_store_Z(&(base->B), base_B_num, base_B_den, n, m, lb_num, lb_den) *
            rat_poly_store_Z(&(base->C), base_C_num, base_C_den, n, m, lc_num, lc_den) *
            rat_poly_store_Z(&(point->x), point_x_num, point_x_den, n, m, lpx_num, lpx_den) *
            rat_poly_store_Z(&(point->y), point_y_num, point_y_den, n, m, lpy_num, lpy_den) *
            rat_poly_store_Z(&(angle->det), angle_det_num, angle_det_den, n, m, ldet_num, ldet_den) *
            rat_poly_store_Z(&(angle->dot), angle_dot_num, angle_dot_den, n, m, ldot_num, ldot_den)
    Ensure line_through_point_angle_positive_result_frame_Z
             (ws, base, point, angle,
              out_A_num, out_A_den, out_B_num, out_B_den, out_C_num, out_C_den,
              dot_A_num, dot_A_den, det_B_num, det_B_den,
              det_A_num, det_A_den, dot_B_num, dot_B_den,
              point_x_pad_num, point_x_pad_den, point_y_pad_num, point_y_pad_den,
              ax_num, ax_den, by_num, by_den, ax_plus_by_num, ax_plus_by_den,
              sub_tmp1, sub_tmp2, b_sub_tmp1, b_sub_tmp2, c_sub_tmp1, c_sub_tmp2,
              base_A_num, base_A_den, base_B_num, base_B_den, base_C_num, base_C_den,
              point_x_num, point_x_den, point_y_num, point_y_den,
              angle_det_num, angle_det_den, angle_dot_num, angle_dot_den,
              n, m,
              la_num, la_den, lb_num, lb_den, lc_num, lc_den,
              lpx_num, lpx_den, lpy_num, lpy_den,
              ldet_num, ldet_den, ldot_num, ldot_den)
*/
{
  poly_frac_mul(&(ws->dot_A), &(angle->dot), &(base->A));
  poly_frac_mul(&(ws->det_B), &(angle->det), &(base->B));
  poly_frac_sub(&(ws->out.A), ws->op_ws.sub_tmp1, ws->op_ws.sub_tmp2,
                &(ws->dot_A), &(ws->det_B));

  poly_frac_mul(&(ws->det_A), &(angle->det), &(base->A));
  poly_frac_mul(&(ws->dot_B), &(angle->dot), &(base->B));
  poly_frac_add(&(ws->out.B), ws->b_sub_tmp1, ws->b_sub_tmp2,
                &(ws->det_A), &(ws->dot_B));

  rat_poly_pad(&(ws->point_x_pad), &(point->x),
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1);
  rat_poly_pad(&(ws->point_y_pad), &(point->y),
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1);
  poly_frac_mul(&(ws->ax), &(ws->out.A), &(ws->point_x_pad));
  poly_frac_mul(&(ws->b_y), &(ws->out.B), &(ws->point_y_pad));
  poly_frac_add(&(ws->ax_plus_by), ws->c_sub_tmp1, ws->c_sub_tmp2,
                &(ws->ax), &(ws->b_y));
  rat_poly_neg(&(ws->out.C), &(ws->ax_plus_by));
  return;
}

void rat_line_through_point_angle_negative_impl(struct rat_line_through_point_angle_workspace *ws,
                                                struct rat_line *base,
                                                struct rat_point *point,
                                                struct rat_angle *angle,
                                                int n, int m)
/*@ With out_A_num out_A_den old_out_A_num_deg old_out_A_den_deg
         out_B_num out_B_den old_out_B_num_deg old_out_B_den_deg
         out_C_num out_C_den old_out_C_num_deg old_out_C_den_deg
         dot_A_num dot_A_den old_dot_A_num_deg old_dot_A_den_deg
         det_B_num det_B_den old_det_B_num_deg old_det_B_den_deg
         det_A_num det_A_den old_det_A_num_deg old_det_A_den_deg
         dot_B_num dot_B_den old_dot_B_num_deg old_dot_B_den_deg
         point_x_pad_num point_x_pad_den old_point_x_pad_num_deg old_point_x_pad_den_deg
         point_y_pad_num point_y_pad_den old_point_y_pad_num_deg old_point_y_pad_den_deg
         ax_num ax_den old_ax_num_deg old_ax_den_deg
         by_num by_den old_by_num_deg old_by_den_deg
         ax_plus_by_num ax_plus_by_den old_ax_plus_by_num_deg old_ax_plus_by_den_deg
         base_A_num base_A_den base_B_num base_B_den base_C_num base_C_den
         point_x_num point_x_den point_y_num point_y_den
         angle_det_num angle_det_den angle_dot_num angle_dot_den
         sub_tmp1 sub_tmp2 b_sub_tmp1 b_sub_tmp2 c_sub_tmp1 c_sub_tmp2
         la_num la_den lb_num lb_den lc_num lc_den
         lpx_num lpx_den lpy_num lpy_den
         ldet_num ldet_den ldot_num ldot_den
    Require ws != 0 && base != 0 && point != 0 && angle != 0 &&
            &(ws->out.A) != 0 && &(ws->out.B) != 0 && &(ws->out.C) != 0 &&
            &(ws->dot_A) != 0 && &(ws->det_B) != 0 &&
            &(ws->det_A) != 0 && &(ws->dot_B) != 0 &&
            &(ws->point_x_pad) != 0 && &(ws->point_y_pad) != 0 &&
            &(ws->ax) != 0 && &(ws->b_y) != 0 && &(ws->ax_plus_by) != 0 &&
            &(base->A) != 0 && &(base->B) != 0 && &(base->C) != 0 &&
            &(point->x) != 0 && &(point->y) != 0 &&
            &(angle->det) != 0 && &(angle->dot) != 0 &&
            sub_tmp1 != 0 && sub_tmp2 != 0 &&
            b_sub_tmp1 != 0 && b_sub_tmp2 != 0 &&
            c_sub_tmp1 != 0 && c_sub_tmp2 != 0 &&
            line_through_point_angle_negative_call_ready_Z
              (la_num, la_den, lb_num, lb_den,
               lpx_num, lpx_den, lpy_num, lpy_den,
               ldet_num, ldet_den, ldot_num, ldot_den, n, m) &&
            rat_poly_store_undef_Z
              (&(ws->out.A), out_A_num, out_A_den,
               old_out_A_num_deg, old_out_A_den_deg,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.B), out_B_num, out_B_den,
               old_out_B_num_deg, old_out_B_den_deg,
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z
              (&(ws->out.C), out_C_num, out_C_den,
               old_out_C_num_deg, old_out_C_den_deg,
               (((n + n - 1) + (m + m - 1) - 1) +
                ((n + n - 1) + (m + m - 1) - 1) - 1) +
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) - 1,
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) +
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->dot_A), dot_A_num, dot_A_den,
              old_dot_A_num_deg, old_dot_A_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z(&(ws->det_B), det_B_num, det_B_den,
              old_det_B_num_deg, old_det_B_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z(&(ws->det_A), det_A_num, det_A_den,
              old_det_A_num_deg, old_det_A_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z(&(ws->dot_B), dot_B_num, dot_B_den,
              old_dot_B_num_deg, old_dot_B_den_deg, n + n - 1, m + m - 1) *
            rat_poly_store_undef_Z(&(ws->point_x_pad), point_x_pad_num, point_x_pad_den,
              old_point_x_pad_num_deg, old_point_x_pad_den_deg,
              (n + n - 1) + (m + m - 1) - 1,
              (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->point_y_pad), point_y_pad_num, point_y_pad_den,
              old_point_y_pad_num_deg, old_point_y_pad_den_deg,
              (n + n - 1) + (m + m - 1) - 1,
              (m + m - 1) + (m + m - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->ax), ax_num, ax_den,
              old_ax_num_deg, old_ax_den_deg,
              ((n + n - 1) + (m + m - 1) - 1) +
              ((n + n - 1) + (m + m - 1) - 1) - 1,
              ((m + m - 1) + (m + m - 1) - 1) +
              ((m + m - 1) + (m + m - 1) - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->b_y), by_num, by_den,
              old_by_num_deg, old_by_den_deg,
              ((n + n - 1) + (m + m - 1) - 1) +
              ((n + n - 1) + (m + m - 1) - 1) - 1,
              ((m + m - 1) + (m + m - 1) - 1) +
              ((m + m - 1) + (m + m - 1) - 1) - 1) *
            rat_poly_store_undef_Z(&(ws->ax_plus_by), ax_plus_by_num, ax_plus_by_den,
              old_ax_plus_by_num_deg, old_ax_plus_by_den_deg,
              (((n + n - 1) + (m + m - 1) - 1) +
               ((n + n - 1) + (m + m - 1) - 1) - 1) +
              (((m + m - 1) + (m + m - 1) - 1) +
               ((m + m - 1) + (m + m - 1) - 1) - 1) - 1,
              (((m + m - 1) + (m + m - 1) - 1) +
               ((m + m - 1) + (m + m - 1) - 1) - 1) +
              (((m + m - 1) + (m + m - 1) - 1) +
               ((m + m - 1) + (m + m - 1) - 1) - 1) - 1) *
            store(&(ws->op_ws.sub_tmp1), int*, sub_tmp1) *
            store(&(ws->op_ws.sub_tmp2), int*, sub_tmp2) *
            store(&(ws->b_sub_tmp1), int*, b_sub_tmp1) *
            store(&(ws->b_sub_tmp2), int*, b_sub_tmp2) *
            store(&(ws->c_sub_tmp1), int*, c_sub_tmp1) *
            store(&(ws->c_sub_tmp2), int*, c_sub_tmp2) *
            IntArray::undef_full(sub_tmp1, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full(sub_tmp2, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full(b_sub_tmp1, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full(b_sub_tmp2, (n + n - 1) + (m + m - 1) - 1) *
            IntArray::undef_full
              (c_sub_tmp1,
               (((n + n - 1) + (m + m - 1) - 1) +
                ((n + n - 1) + (m + m - 1) - 1) - 1) +
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) - 1) *
            IntArray::undef_full
              (c_sub_tmp2,
               (((n + n - 1) + (m + m - 1) - 1) +
                ((n + n - 1) + (m + m - 1) - 1) - 1) +
               (((m + m - 1) + (m + m - 1) - 1) +
                ((m + m - 1) + (m + m - 1) - 1) - 1) - 1) *
            rat_poly_store_Z(&(base->A), base_A_num, base_A_den, n, m, la_num, la_den) *
            rat_poly_store_Z(&(base->B), base_B_num, base_B_den, n, m, lb_num, lb_den) *
            rat_poly_store_Z(&(base->C), base_C_num, base_C_den, n, m, lc_num, lc_den) *
            rat_poly_store_Z(&(point->x), point_x_num, point_x_den, n, m, lpx_num, lpx_den) *
            rat_poly_store_Z(&(point->y), point_y_num, point_y_den, n, m, lpy_num, lpy_den) *
            rat_poly_store_Z(&(angle->det), angle_det_num, angle_det_den, n, m, ldet_num, ldet_den) *
            rat_poly_store_Z(&(angle->dot), angle_dot_num, angle_dot_den, n, m, ldot_num, ldot_den)
    Ensure line_through_point_angle_negative_result_frame_Z
             (ws, base, point, angle,
              out_A_num, out_A_den, out_B_num, out_B_den, out_C_num, out_C_den,
              dot_A_num, dot_A_den, det_B_num, det_B_den,
              det_A_num, det_A_den, dot_B_num, dot_B_den,
              point_x_pad_num, point_x_pad_den, point_y_pad_num, point_y_pad_den,
              ax_num, ax_den, by_num, by_den, ax_plus_by_num, ax_plus_by_den,
              sub_tmp1, sub_tmp2, b_sub_tmp1, b_sub_tmp2, c_sub_tmp1, c_sub_tmp2,
              base_A_num, base_A_den, base_B_num, base_B_den, base_C_num, base_C_den,
              point_x_num, point_x_den, point_y_num, point_y_den,
              angle_det_num, angle_det_den, angle_dot_num, angle_dot_den,
              n, m,
              la_num, la_den, lb_num, lb_den, lc_num, lc_den,
              lpx_num, lpx_den, lpy_num, lpy_den,
              ldet_num, ldet_den, ldot_num, ldot_den)
*/
{
  poly_frac_mul(&(ws->dot_A), &(angle->dot), &(base->A));
  poly_frac_mul(&(ws->det_B), &(angle->det), &(base->B));
  poly_frac_add(&(ws->out.A), ws->op_ws.sub_tmp1, ws->op_ws.sub_tmp2,
                &(ws->dot_A), &(ws->det_B));

  poly_frac_mul(&(ws->det_A), &(angle->det), &(base->A));
  poly_frac_mul(&(ws->dot_B), &(angle->dot), &(base->B));
  poly_frac_sub(&(ws->out.B), ws->b_sub_tmp1, ws->b_sub_tmp2,
                &(ws->dot_B), &(ws->det_A));

  rat_poly_pad(&(ws->point_x_pad), &(point->x),
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1);
  rat_poly_pad(&(ws->point_y_pad), &(point->y),
               (n + n - 1) + (m + m - 1) - 1,
               (m + m - 1) + (m + m - 1) - 1);
  poly_frac_mul(&(ws->ax), &(ws->out.A), &(ws->point_x_pad));
  poly_frac_mul(&(ws->b_y), &(ws->out.B), &(ws->point_y_pad));
  poly_frac_add(&(ws->ax_plus_by), ws->c_sub_tmp1, ws->c_sub_tmp2,
                &(ws->ax), &(ws->b_y));
  rat_poly_neg(&(ws->out.C), &(ws->ax_plus_by));
  return;
}

