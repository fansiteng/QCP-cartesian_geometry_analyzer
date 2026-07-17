#include "int_array_def.h"
#include "rat_poly_def.h"
#include "rat_poly_extra.h"
#include "rat_poly_ops.h"

void poly_pad_copy(int *out, int *a, int n, int target)
/*@ With l
    Require 0 <= n && n <= target && target < INT_MAX &&
            Zlength(l) == n &&
            IntArray::undef_full(out, target) *
            IntArray::full(a, n, l)
    Ensure IntArray::full(out, target, poly_pad_Z(l, target)) *
           IntArray::full(a, n, l)
*/
;

static int rat_poly_general_max_int(int a, int b)
/*@ Require INT_MIN <= a && a <= INT_MAX &&
            INT_MIN <= b && b <= INT_MAX && emp
    Ensure __return == rat_poly_max_Z(a, b) &&
           INT_MIN <= __return && __return <= INT_MAX && emp
*/
{
  return a < b ? b : a;
}

void rat_poly_pad_pair(struct rat_poly_binary_workspace *ws,
                       struct rat_poly *a,
                       struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         a_num a_den b_num b_den an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_pad_pair_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
    Ensure rat_poly_pad_pair_spec_R
             (la_num, la_den, lb_num, lb_den, an, am, bn, bm,
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) &&
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
*/
{
  /*@ Assert ws == ws@pre && a == a@pre && b == b@pre &&
             ws != 0 && a != 0 && b != 0 &&
             &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
             ws@pre != 0 && a@pre != 0 && b@pre != 0 &&
             &(ws@pre->lhs) != 0 && &(ws@pre->rhs) != 0 &&
             rat_poly_pad_pair_call_ready_Z
               (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
             rat_poly_store_undef_Z
               (&(ws->lhs), lhs_num, lhs_den,
                old_lhs_num_deg, old_lhs_den_deg,
                rat_poly_general_num_deg_Z(an, bn),
                rat_poly_general_den_deg_Z(am, bm)) *
             rat_poly_store_undef_Z
               (&(ws->rhs), rhs_num, rhs_den,
                old_rhs_num_deg, old_rhs_den_deg,
                rat_poly_general_num_deg_Z(an, bn),
                rat_poly_general_den_deg_Z(am, bm)) *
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
  */
  int target_num_deg = rat_poly_general_max_int(a->num_deg, b->num_deg);
  int target_den_deg = rat_poly_general_max_int(a->den_deg, b->den_deg);

  /*@ Assert ws == ws@pre && a == a@pre && b == b@pre &&
             ws@pre != 0 && a@pre != 0 && b@pre != 0 &&
             &(ws@pre->lhs) != 0 && &(ws@pre->rhs) != 0 &&
             target_num_deg == rat_poly_general_num_deg_Z(an, bn) &&
             target_den_deg == rat_poly_general_den_deg_Z(am, bm) &&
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

  /*@ Assert ws == ws@pre && a == a@pre && b == b@pre &&
             ws@pre != 0 && a@pre != 0 && b@pre != 0 &&
             &(ws@pre->lhs) != 0 && &(ws@pre->rhs) != 0 &&
             target_num_deg == rat_poly_general_num_deg_Z(an, bn) &&
             target_den_deg == rat_poly_general_den_deg_Z(am, bm) &&
             rat_poly_pad_call_ready_Z
               (lb_num, lb_den, bn, bm,
                target_num_deg, target_den_deg) &&
             rat_poly_store_Z
               (&(ws->lhs), lhs_num, lhs_den,
                target_num_deg, target_den_deg,
                poly_pad_Z(la_num, target_num_deg),
                poly_pad_Z(la_den, target_den_deg)) *
             rat_poly_store_undef_Z
               (&(ws->rhs), rhs_num, rhs_den,
                old_rhs_num_deg, old_rhs_den_deg,
                target_num_deg, target_den_deg) *
             rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
             rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
  */
  rat_poly_pad(&(ws->rhs), b, target_num_deg, target_den_deg);

  /*@ Assert rat_poly_pad_pair_spec_R
               (la_num, la_den, lb_num, lb_den, an, am, bn, bm,
                rat_poly_general_pad_num_Z(la_num, an, bn),
                rat_poly_general_pad_den_Z(la_den, am, bm),
                rat_poly_general_pad_num_Z(lb_num, an, bn),
                rat_poly_general_pad_den_Z(lb_den, am, bm)) &&
             rat_poly_store_Z
               (&(ws@pre->lhs), lhs_num, lhs_den,
                rat_poly_general_num_deg_Z(an, bn),
                rat_poly_general_den_deg_Z(am, bm),
                rat_poly_general_pad_num_Z(la_num, an, bn),
                rat_poly_general_pad_den_Z(la_den, am, bm)) *
             rat_poly_store_Z
               (&(ws@pre->rhs), rhs_num, rhs_den,
                rat_poly_general_num_deg_Z(an, bn),
                rat_poly_general_den_deg_Z(am, bm),
                rat_poly_general_pad_num_Z(lb_num, an, bn),
                rat_poly_general_pad_den_Z(lb_den, am, bm)) *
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

void rat_poly_add_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den sub_tmp1 sub_tmp2
         an am bn bm la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_add_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1,
               rat_poly_general_den_deg_Z(am, bm) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
            store(&(ws->sub_tmp1), int*, sub_tmp1) *
            store(&(ws->sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full
              (sub_tmp1,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            IntArray::undef_full
              (sub_tmp2,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1)
    Ensure rat_poly_add_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_add_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_add_general_den_Z(la_den, lb_den, am, bm),
              an, am, bn, bm) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_general_den_deg_Z(am, bm) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_add_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_add_general_den_Z(la_den, lb_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
           store(&(ws->sub_tmp1), int*, sub_tmp1) *
           store(&(ws->sub_tmp2), int*, sub_tmp2) *
           IntArray::full
             (sub_tmp1,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              poly_mul_Z
                (rat_poly_general_pad_num_Z(la_num, an, bn),
                 rat_poly_general_pad_den_Z(lb_den, am, bm))) *
           IntArray::full
             (sub_tmp2,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              poly_mul_Z
                (rat_poly_general_pad_num_Z(lb_num, an, bn),
                 rat_poly_general_pad_den_Z(la_den, am, bm)))
*/
{
  rat_poly_pad_pair(ws, a, b);
  poly_frac_add(out, ws->sub_tmp1, ws->sub_tmp2, &(ws->lhs), &(ws->rhs));
}

void rat_poly_sub_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den sub_tmp1 sub_tmp2
         an am bn bm la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_sub_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1,
               rat_poly_general_den_deg_Z(am, bm) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
            store(&(ws->sub_tmp1), int*, sub_tmp1) *
            store(&(ws->sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full
              (sub_tmp1,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            IntArray::undef_full
              (sub_tmp2,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1)
    Ensure rat_poly_sub_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_sub_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_sub_general_den_Z(la_den, lb_den, am, bm),
              an, am, bn, bm) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_general_den_deg_Z(am, bm) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_sub_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_sub_general_den_Z(la_den, lb_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
           store(&(ws->sub_tmp1), int*, sub_tmp1) *
           store(&(ws->sub_tmp2), int*, sub_tmp2) *
           IntArray::full
             (sub_tmp1,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              poly_mul_Z
                (rat_poly_general_pad_num_Z(la_num, an, bn),
                 rat_poly_general_pad_den_Z(lb_den, am, bm))) *
           IntArray::full
             (sub_tmp2,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              poly_mul_Z
                (rat_poly_general_pad_num_Z(lb_num, an, bn),
                 rat_poly_general_pad_den_Z(la_den, am, bm)))
*/
{
  rat_poly_pad_pair(ws, a, b);
  poly_frac_sub(out, ws->sub_tmp1, ws->sub_tmp2, &(ws->lhs), &(ws->rhs));
}

void rat_poly_mul_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_mul_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_num_deg_Z(an, bn) - 1,
               rat_poly_general_den_deg_Z(am, bm) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
    Ensure rat_poly_mul_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_mul_general_num_Z(la_num, lb_num, an, bn),
              rat_poly_mul_general_den_Z(la_den, lb_den, am, bm),
              an, am, bn, bm) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_num_deg_Z(an, bn) - 1,
              rat_poly_general_den_deg_Z(am, bm) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_mul_general_num_Z(la_num, lb_num, an, bn),
              rat_poly_mul_general_den_Z(la_den, lb_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
*/
{
  rat_poly_pad_pair(ws, a, b);
  poly_frac_mul(out, &(ws->lhs), &(ws->rhs));
}

void rat_poly_square_general(struct rat_poly_binary_workspace *ws,
                             struct rat_poly *out,
                             struct rat_poly *a)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den an am la_num la_den
    Require ws != 0 && out != 0 && a != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            out != &(ws->lhs) && out != &(ws->rhs) &&
            a != &(ws->lhs) && a != &(ws->rhs) &&
            out != a &&
            0 <= an && 0 <= am &&
            an < INT_MAX && am < INT_MAX &&
            Zlength(la_num) == an && Zlength(la_den) == am &&
            rat_poly_mul_general_call_ready_Z
              (la_num, la_den, la_num, la_den, an, am, an, am) &&
            store(&(ws->lhs.num), int*, lhs_num) *
            store(&(ws->lhs.num_deg), int, old_lhs_num_deg) *
            store(&(ws->lhs.den), int*, lhs_den) *
            store(&(ws->lhs.den_deg), int, old_lhs_den_deg) *
            IntArray::undef_full(lhs_num, an) *
            IntArray::undef_full(lhs_den, am) *
            store(&(ws->rhs.num), int*, rhs_num) *
            store(&(ws->rhs.num_deg), int, old_rhs_num_deg) *
            store(&(ws->rhs.den), int*, rhs_den) *
            store(&(ws->rhs.den_deg), int, old_rhs_den_deg) *
            IntArray::undef_full(rhs_num, an) *
            IntArray::undef_full(rhs_den, am) *
            store(&(out->num), int*, out_num) *
            store(&(out->num_deg), int, old_out_num_deg) *
            store(&(out->den), int*, out_den) *
            store(&(out->den_deg), int, old_out_den_deg) *
            IntArray::undef_full(out_num, an + an - 1) *
            IntArray::undef_full(out_den, am + am - 1) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, an) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, am) *
            IntArray::full(a_num, an, la_num) *
            IntArray::full(a_den, am, la_den)
    Ensure rat_poly_mul_general_spec_R
             (la_num, la_den, la_num, la_den,
              rat_poly_mul_general_num_Z(la_num, la_num, an, an),
              rat_poly_mul_general_den_Z(la_den, la_den, am, am),
              an, am, an, am) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              an + an - 1, am + am - 1,
              rat_poly_mul_general_num_Z(la_num, la_num, an, an),
              rat_poly_mul_general_den_Z(la_den, la_den, am, am)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              an, am, la_num, la_den) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              an, am, la_num, la_den) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den)
*/
{
  int n = a->num_deg;
  int m = a->den_deg;
  poly_pad_copy(ws->lhs.num, a->num, n, n);
  poly_pad_copy(ws->lhs.den, a->den, m, m);
  ws->lhs.num_deg = n;
  ws->lhs.den_deg = m;
  poly_pad_copy(ws->rhs.num, a->num, n, n);
  poly_pad_copy(ws->rhs.den, a->den, m, m);
  ws->rhs.num_deg = n;
  ws->rhs.den_deg = m;
  /*@ Assert ws == ws@pre && out == out@pre && a == a@pre &&
             n == an && m == am &&
             ws != 0 && out != 0 && a != 0 &&
             &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
             rat_poly_mul_general_call_ready_Z
               (la_num, la_den, la_num, la_den, an, am, an, am) &&
             poly_frac_mul_call_ready_Z(la_num, la_den, la_num, la_den, an, am) &&
             rat_poly_store_Z(&(ws->lhs), lhs_num, lhs_den, an, am,
                              la_num, la_den) *
             rat_poly_store_Z(&(ws->rhs), rhs_num, rhs_den, an, am,
                              la_num, la_den) *
             rat_poly_store_undef_Z(out, out_num, out_den,
                                    old_out_num_deg, old_out_den_deg,
                                    an + an - 1, am + am - 1) *
             rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den)
  */
  poly_frac_mul(out, &(ws->lhs), &(ws->rhs));
}

void rat_poly_div_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_div_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1,
               rat_poly_general_den_deg_Z(am, bm) +
                 rat_poly_general_num_deg_Z(an, bn) - 1) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
    Ensure rat_poly_div_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_div_general_num_Z(la_num, lb_den, an, am, bn, bm),
              rat_poly_div_general_den_Z(la_den, lb_num, an, am, bn, bm),
              an, am, bn, bm) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_general_den_deg_Z(am, bm) +
                rat_poly_general_num_deg_Z(an, bn) - 1,
              rat_poly_div_general_num_Z(la_num, lb_den, an, am, bn, bm),
              rat_poly_div_general_den_Z(la_den, lb_num, an, am, bn, bm)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
*/
{
  rat_poly_pad_pair(ws, a, b);
  poly_frac_div(out, &(ws->lhs), &(ws->rhs));
}

void poly_neg_copy(int *out, int *a, int n)
/*@ With l
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            IntArray::undef_full(out, n) *
            IntArray::full(a, n, l) &&
            (forall (k: Z), 0 <= k && k < n =>
                INT_MIN <= - l[k] && - l[k] <= INT_MAX)
    Ensure IntArray::full(out, n, poly_neg_Z(l)) *
           IntArray::full(a, n, l)
*/
{
  /*@ Inv Assert
      0 <= i && i <= n@pre &&
      out == out@pre && a == a@pre && n == n@pre &&
      0 <= n@pre && n@pre < INT_MAX &&
      Zlength(l) == n@pre &&
      (forall (k: Z), 0 <= k && k < n@pre =>
          INT_MIN <= - l[k] && - l[k] <= INT_MAX) &&
      IntArray::seg(out@pre, 0, i, poly_neg_Z(sublist(0, i, l))) *
      IntArray::undef_seg(out@pre, i, n@pre) *
      IntArray::full(a@pre, n@pre, l)
  */
  for (int i = 0; i < n; ++i) {
    out[i] = -a[i];
  }
}

void poly_pad_copy(int *out, int *a, int n, int target)
/*@ With l
    Require 0 <= n && n <= target && target < INT_MAX &&
            Zlength(l) == n &&
            IntArray::undef_full(out, target) *
            IntArray::full(a, n, l)
    Ensure IntArray::full(out, target, poly_pad_Z(l, target)) *
           IntArray::full(a, n, l)
*/
{
  int i;
  /*@ Inv Assert
      0 <= i && i <= n@pre &&
      out == out@pre && a == a@pre &&
      n == n@pre && target == target@pre &&
      0 <= n@pre && n@pre <= target@pre && target@pre < INT_MAX &&
      Zlength(l) == n@pre &&
      IntArray::seg(out@pre, 0, i, sublist(0, i, l)) *
      IntArray::undef_seg(out@pre, i, target@pre) *
      IntArray::full(a@pre, n@pre, l)
  */
  for (i = 0; i < n; ++i) {
    out[i] = a[i];
  }

  /*@ Inv Assert
      n@pre <= i && i <= target@pre &&
      out == out@pre && a == a@pre &&
      n == n@pre && target == target@pre &&
      0 <= n@pre && n@pre <= target@pre && target@pre < INT_MAX &&
      Zlength(l) == n@pre &&
      IntArray::seg(out@pre, 0, n@pre, l) *
      IntArray::seg(out@pre, n@pre, i, zeros(i - n@pre)) *
      IntArray::undef_seg(out@pre, i, target@pre) *
      IntArray::full(a@pre, n@pre, l)
  */
  for (i = n; i < target; ++i) {
    out[i] = 0;
  }
}

void rat_poly_neg(struct rat_poly *out, struct rat_poly *a)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den n m la_num la_den
    Require out != 0 && a != 0 &&
            1 <= n && 1 <= m &&
            n < INT_MAX && m < INT_MAX &&
            Zlength(la_num) == n && Zlength(la_den) == m &&
            (forall (k: Z), 0 <= k && k < n =>
                INT_MIN <= - la_num[k] && - la_num[k] <= INT_MAX) &&
            store(&(out->num), int*, out_num) *
            store(&(out->num_deg), int, old_out_num_deg) *
            store(&(out->den), int*, out_den) *
            store(&(out->den_deg), int, old_out_den_deg) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, n) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, m) *
            IntArray::undef_full(out_num, n) *
            IntArray::undef_full(out_den, m) *
            IntArray::full(a_num, n, la_num) *
            IntArray::full(a_den, m, la_den)
    Ensure rat_poly_neg_spec_R(la_num, la_den, poly_neg_Z(la_num), la_den) &&
           store(&(out->num), int*, out_num) *
           store(&(out->num_deg), int, n) *
           store(&(out->den), int*, out_den) *
           store(&(out->den_deg), int, m) *
           store(&(a->num), int*, a_num) *
           store(&(a->num_deg), int, n) *
           store(&(a->den), int*, a_den) *
           store(&(a->den_deg), int, m) *
           IntArray::full(out_num, n, poly_neg_Z(la_num)) *
           IntArray::full(out_den, m, la_den) *
           IntArray::full(a_num, n, la_num) *
           IntArray::full(a_den, m, la_den)
*/
{
  int n = a->num_deg;
  int m = a->den_deg;
  poly_neg_copy(out->num, a->num, n);
  poly_pad_copy(out->den, a->den, m, m);
  out->num_deg = n;
  out->den_deg = m;
}

void rat_poly_pad(struct rat_poly *out, struct rat_poly *a,
                  int target_num_deg, int target_den_deg)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den n m la_num la_den
    Require out != 0 && a != 0 &&
            0 <= n && n <= target_num_deg &&
            0 <= m && m <= target_den_deg &&
            target_num_deg < INT_MAX && target_den_deg < INT_MAX &&
            Zlength(la_num) == n && Zlength(la_den) == m &&
            store(&(out->num), int*, out_num) *
            store(&(out->num_deg), int, old_out_num_deg) *
            store(&(out->den), int*, out_den) *
            store(&(out->den_deg), int, old_out_den_deg) *
            IntArray::undef_full(out_num, target_num_deg) *
            IntArray::undef_full(out_den, target_den_deg) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, n) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, m) *
            IntArray::full(a_num, n, la_num) *
            IntArray::full(a_den, m, la_den)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den, target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) &&
           store(&(out->num), int*, out_num) *
           store(&(out->num_deg), int, target_num_deg) *
           store(&(out->den), int*, out_den) *
           store(&(out->den_deg), int, target_den_deg) *
           store(&(a->num), int*, a_num) *
           store(&(a->num_deg), int, n) *
           store(&(a->den), int*, a_den) *
           store(&(a->den_deg), int, m) *
           IntArray::full(out_num, target_num_deg,
                          poly_pad_Z(la_num, target_num_deg)) *
           IntArray::full(out_den, target_den_deg,
                          poly_pad_Z(la_den, target_den_deg)) *
           IntArray::full(a_num, n, la_num) *
           IntArray::full(a_den, m, la_den)
*/
{
  int n = a->num_deg;
  int m = a->den_deg;
  poly_pad_copy(out->num, a->num, n, target_num_deg);
  poly_pad_copy(out->den, a->den, m, target_den_deg);
  out->num_deg = target_num_deg;
  out->den_deg = target_den_deg;
}

/* General rational-polynomial operations with degree padding. */
