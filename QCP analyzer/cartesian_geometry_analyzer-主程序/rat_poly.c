#include "int_array_def.h"
#include "rat_poly_def.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib */

/*@ Extern Coq (poly_add_Z : list Z -> list Z -> list Z)
               (poly_sub_Z : list Z -> list Z -> list Z)
               (poly_mul_Z : list Z -> list Z -> list Z)
               (poly_add_spec_R : list Z -> list Z -> list Z -> Prop)
               (poly_sub_spec_R : list Z -> list Z -> list Z -> Prop)
               (poly_mul_spec_R : list Z -> list Z -> list Z -> Prop)
               (poly_mul_prefix_Z : list Z -> list Z -> Z -> list Z)
               (poly_mul_cell_prefix_Z : list Z -> list Z -> Z -> Z -> list Z)
               (poly_nonzero_Z : list Z -> Prop)
               (poly_zero_Z : list Z -> Prop)
               (poly_frac_add_num_Z : list Z -> list Z -> list Z -> list Z -> list Z)
               (poly_frac_add_den_Z : list Z -> list Z -> list Z)
               (poly_frac_add_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_sub_num_Z : list Z -> list Z -> list Z -> list Z -> list Z)
               (poly_frac_sub_den_Z : list Z -> list Z -> list Z)
               (poly_frac_sub_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_sub_int_safe_Z : list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_mul_num_Z : list Z -> list Z -> list Z)
               (poly_frac_mul_den_Z : list Z -> list Z -> list Z)
               (poly_frac_mul_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_div_num_Z : list Z -> list Z -> list Z)
               (poly_frac_div_den_Z : list Z -> list Z -> list Z)
               (poly_frac_div_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (rat_poly_eq_Z : list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_coeff_in_int_range_Z : list Z -> Prop)
               (rat_line_normalized_spec_R : list Z -> list Z -> list Z -> list Z -> Prop)
               (line_slope_neq_Z : list Z -> list Z -> list Z -> list Z ->
                                   list Z -> list Z -> list Z -> list Z -> Prop)
               (line_det_num_Z : list Z -> list Z -> list Z -> list Z ->
                                 list Z -> list Z -> list Z -> list Z -> list Z)
               (line_det_den_Z : list Z -> list Z -> list Z -> list Z ->
                                 list Z -> list Z -> list Z -> list Z -> list Z)
               (line_x_pre_num_Z : list Z -> list Z -> list Z -> list Z ->
                                   list Z -> list Z -> list Z -> list Z -> list Z)
               (line_x_pre_den_Z : list Z -> list Z -> list Z -> list Z ->
                                   list Z -> list Z -> list Z -> list Z -> list Z)
               (line_y_pre_num_Z : list Z -> list Z -> list Z -> list Z ->
                                   list Z -> list Z -> list Z -> list Z -> list Z)
               (line_y_pre_den_Z : list Z -> list Z -> list Z -> list Z ->
                                   list Z -> list Z -> list Z -> list Z -> list Z)
               (line_intersection_x_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z)
               (line_intersection_x_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z)
               (line_intersection_y_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z)
               (line_intersection_y_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z)
               (line_intersection_spec_R :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Prop)
*/

void poly_add(int *c, int *a, int *b, int n)
/*@ With l1 l2
    Require 0 <= n && n < INT_MAX &&
            Zlength(l1) == n && Zlength(l2) == n &&
            IntArray::full(a, n, l1) *
            IntArray::full(b, n, l2) *
            IntArray::undef_full(c, n) &&
            (forall (k: Z), 0 <= k && k < n =>
                INT_MIN <= l1[k] + l2[k] && l1[k] + l2[k] <= INT_MAX)
    Ensure poly_add_spec_R(l1, l2, poly_add_Z(l1, l2)) &&
           IntArray::full(a, n, l1) *
           IntArray::full(b, n, l2) *
           IntArray::full(c, n, poly_add_Z(l1, l2))
*/;

void poly_sub(int *c, int *a, int *b, int n)
/*@ With l1 l2
    Require 0 <= n && n < INT_MAX &&
            Zlength(l1) == n && Zlength(l2) == n &&
            IntArray::full(a, n, l1) *
            IntArray::full(b, n, l2) *
            IntArray::undef_full(c, n) &&
            (forall (k: Z), 0 <= k && k < n =>
                INT_MIN <= l1[k] - l2[k] && l1[k] - l2[k] <= INT_MAX)
    Ensure poly_sub_spec_R(l1, l2, poly_sub_Z(l1, l2)) &&
           IntArray::full(a, n, l1) *
           IntArray::full(b, n, l2) *
           IntArray::full(c, n, poly_sub_Z(l1, l2))
*/;

void poly_mul(int *c, int *a, int n, int *b, int m)
/*@ With l1 l2
    Require 1 <= n && 1 <= m && n + m - 1 < INT_MAX &&
            Zlength(l1) == n && Zlength(l2) == m &&
            IntArray::full(a, n, l1) *
            IntArray::full(b, m, l2) *
            IntArray::undef_full(c, n + m - 1) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(l1, l2)[k] && poly_mul_Z(l1, l2)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= l1[i] * l2[j] && l1[i] * l2[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(l1, l2, i, j)[i + j] + l1[i] * l2[j] &&
                poly_mul_cell_prefix_Z(l1, l2, i, j)[i + j] + l1[i] * l2[j] <= INT_MAX)
    Ensure poly_mul_spec_R(l1, l2, poly_mul_Z(l1, l2)) &&
           IntArray::full(a, n, l1) *
           IntArray::full(b, m, l2) *
           IntArray::full(c, n + m - 1, poly_mul_Z(l1, l2))
*/;

int poly_is_zero(int *a, int n)
/*@ With l
    Require 0 <= n && n < INT_MAX &&
            Zlength(l) == n &&
            IntArray::full(a, n, l)
    Ensure IntArray::full(a, n, l) &&
           0 <= __return && __return <= 1 &&
           ((__return == 1 && poly_zero_Z(l)) ||
            (__return == 0 && poly_nonzero_Z(l)))
*/
{
  int is_zero = 1;
  /*@ Inv Assert
      0 <= i && i <= n@pre &&
      a == a@pre && n == n@pre &&
      Zlength(l) == n@pre &&
      0 <= is_zero && is_zero <= 1 &&
      (is_zero == 1 =>
         forall (k: Z), 0 <= k && k < i => l[k] == 0) &&
      (is_zero == 0 =>
         exists k, 0 <= k && k < i && l[k] != 0) &&
      IntArray::full(a, n@pre, l)
  */
  for (int i = 0; i < n; ++i) {
    if (a[i] != 0) {
      is_zero = 0;
    }
  }
  return is_zero;
}

void poly_frac_add(struct rat_poly *out, int *tmp1, int *tmp2,
                   struct rat_poly *a, struct rat_poly *b)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den n m la_num la_den lb_num lb_den
    Require out != 0 && a != 0 && b != 0 &&
            1 <= n && 1 <= m &&
            n + m - 1 < INT_MAX && m + m - 1 < INT_MAX &&
            Zlength(la_num) == n && Zlength(lb_num) == n &&
            Zlength(la_den) == m && Zlength(lb_den) == m &&
            poly_nonzero_Z(la_den) && poly_nonzero_Z(lb_den) &&
            store(&(out->num), int*, out_num) *
            store(&(out->num_deg), int, old_out_num_deg) *
            store(&(out->den), int*, out_den) *
            store(&(out->den_deg), int, old_out_den_deg) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, n) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, m) *
            store(&(b->num), int*, b_num) *
            store(&(b->num_deg), int, n) *
            store(&(b->den), int*, b_den) *
            store(&(b->den_deg), int, m) *
            IntArray::full(a_num, n, la_num) *
            IntArray::full(a_den, m, la_den) *
            IntArray::full(b_num, n, lb_num) *
            IntArray::full(b_den, m, lb_den) *
            IntArray::undef_full(tmp1, n + m - 1) *
            IntArray::undef_full(tmp2, n + m - 1) *
            IntArray::undef_full(out_num, n + m - 1) *
            IntArray::undef_full(out_den, m + m - 1) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(la_num, lb_den)[k] &&
                poly_mul_Z(la_num, lb_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= la_num[i] * lb_den[j] && la_num[i] * lb_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_num, lb_den, i, j)[i + j] + la_num[i] * lb_den[j] &&
                poly_mul_cell_prefix_Z(la_num, lb_den, i, j)[i + j] + la_num[i] * lb_den[j] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(lb_num, la_den)[k] &&
                poly_mul_Z(lb_num, la_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= lb_num[i] * la_den[j] && lb_num[i] * la_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(lb_num, la_den, i, j)[i + j] + lb_num[i] * la_den[j] &&
                poly_mul_cell_prefix_Z(lb_num, la_den, i, j)[i + j] + lb_num[i] * la_den[j] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(la_num, lb_den)[k] + poly_mul_Z(lb_num, la_den)[k] &&
                poly_mul_Z(la_num, lb_den)[k] + poly_mul_Z(lb_num, la_den)[k] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < m + m - 1 =>
                INT_MIN <= poly_mul_Z(la_den, lb_den)[k] &&
                poly_mul_Z(la_den, lb_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < m =>
                INT_MIN <= la_den[i] * lb_den[j] && la_den[i] * lb_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_den, lb_den, i, j)[i + j] + la_den[i] * lb_den[j] &&
                poly_mul_cell_prefix_Z(la_den, lb_den, i, j)[i + j] + la_den[i] * lb_den[j] <= INT_MAX)
    Ensure poly_frac_add_spec_R
             (la_num, la_den, lb_num, lb_den,
              poly_frac_add_num_Z(la_num, la_den, lb_num, lb_den),
              poly_frac_add_den_Z(la_den, lb_den)) &&
           store(&(out->num), int*, out_num) *
           store(&(out->num_deg), int, n + m - 1) *
           store(&(out->den), int*, out_den) *
           store(&(out->den_deg), int, m + m - 1) *
           store(&(a->num), int*, a_num) *
           store(&(a->num_deg), int, n) *
           store(&(a->den), int*, a_den) *
           store(&(a->den_deg), int, m) *
           store(&(b->num), int*, b_num) *
           store(&(b->num_deg), int, n) *
           store(&(b->den), int*, b_den) *
           store(&(b->den_deg), int, m) *
           IntArray::full(a_num, n, la_num) *
           IntArray::full(a_den, m, la_den) *
           IntArray::full(b_num, n, lb_num) *
           IntArray::full(b_den, m, lb_den) *
           IntArray::full(tmp1, n + m - 1, poly_mul_Z(la_num, lb_den)) *
           IntArray::full(tmp2, n + m - 1, poly_mul_Z(lb_num, la_den)) *
           IntArray::full(out_num, n + m - 1, poly_frac_add_num_Z(la_num, la_den, lb_num, lb_den)) *
           IntArray::full(out_den, m + m - 1, poly_frac_add_den_Z(la_den, lb_den))
*/
{
  int n = a->num_deg;
  int m = a->den_deg;
  poly_mul(tmp1, a->num, n, b->den, m);
  poly_mul(tmp2, b->num, n, a->den, m);
  poly_add(out->num, tmp1, tmp2, n + m - 1);
  poly_mul(out->den, a->den, m, b->den, m);
  out->num_deg = n + m - 1;
  out->den_deg = m + m - 1;
}

void poly_frac_sub(struct rat_poly *out, int *tmp1, int *tmp2,
                   struct rat_poly *a, struct rat_poly *b)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den n m la_num la_den lb_num lb_den
    Require out != 0 && a != 0 && b != 0 &&
            1 <= n && 1 <= m &&
            n + m - 1 < INT_MAX && m + m - 1 < INT_MAX &&
            Zlength(la_num) == n && Zlength(lb_num) == n &&
            Zlength(la_den) == m && Zlength(lb_den) == m &&
            poly_nonzero_Z(la_den) && poly_nonzero_Z(lb_den) &&
            store(&(out->num), int*, out_num) *
            store(&(out->num_deg), int, old_out_num_deg) *
            store(&(out->den), int*, out_den) *
            store(&(out->den_deg), int, old_out_den_deg) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, n) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, m) *
            store(&(b->num), int*, b_num) *
            store(&(b->num_deg), int, n) *
            store(&(b->den), int*, b_den) *
            store(&(b->den_deg), int, m) *
            IntArray::full(a_num, n, la_num) *
            IntArray::full(a_den, m, la_den) *
            IntArray::full(b_num, n, lb_num) *
            IntArray::full(b_den, m, lb_den) *
            IntArray::undef_full(tmp1, n + m - 1) *
            IntArray::undef_full(tmp2, n + m - 1) *
            IntArray::undef_full(out_num, n + m - 1) *
            IntArray::undef_full(out_den, m + m - 1) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(la_num, lb_den)[k] &&
                poly_mul_Z(la_num, lb_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= la_num[i] * lb_den[j] && la_num[i] * lb_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_num, lb_den, i, j)[i + j] + la_num[i] * lb_den[j] &&
                poly_mul_cell_prefix_Z(la_num, lb_den, i, j)[i + j] + la_num[i] * lb_den[j] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(lb_num, la_den)[k] &&
                poly_mul_Z(lb_num, la_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= lb_num[i] * la_den[j] && lb_num[i] * la_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(lb_num, la_den, i, j)[i + j] + lb_num[i] * la_den[j] &&
                poly_mul_cell_prefix_Z(lb_num, la_den, i, j)[i + j] + lb_num[i] * la_den[j] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(la_num, lb_den)[k] - poly_mul_Z(lb_num, la_den)[k] &&
                poly_mul_Z(la_num, lb_den)[k] - poly_mul_Z(lb_num, la_den)[k] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < m + m - 1 =>
                INT_MIN <= poly_mul_Z(la_den, lb_den)[k] &&
                poly_mul_Z(la_den, lb_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < m =>
                INT_MIN <= la_den[i] * lb_den[j] && la_den[i] * lb_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_den, lb_den, i, j)[i + j] + la_den[i] * lb_den[j] &&
                poly_mul_cell_prefix_Z(la_den, lb_den, i, j)[i + j] + la_den[i] * lb_den[j] <= INT_MAX)
    Ensure poly_frac_sub_spec_R
             (la_num, la_den, lb_num, lb_den,
              poly_frac_sub_num_Z(la_num, la_den, lb_num, lb_den),
              poly_frac_sub_den_Z(la_den, lb_den)) &&
           store(&(out->num), int*, out_num) *
           store(&(out->num_deg), int, n + m - 1) *
           store(&(out->den), int*, out_den) *
           store(&(out->den_deg), int, m + m - 1) *
           store(&(a->num), int*, a_num) *
           store(&(a->num_deg), int, n) *
           store(&(a->den), int*, a_den) *
           store(&(a->den_deg), int, m) *
           store(&(b->num), int*, b_num) *
           store(&(b->num_deg), int, n) *
           store(&(b->den), int*, b_den) *
           store(&(b->den_deg), int, m) *
           IntArray::full(a_num, n, la_num) *
           IntArray::full(a_den, m, la_den) *
           IntArray::full(b_num, n, lb_num) *
           IntArray::full(b_den, m, lb_den) *
           IntArray::full(tmp1, n + m - 1, poly_mul_Z(la_num, lb_den)) *
           IntArray::full(tmp2, n + m - 1, poly_mul_Z(lb_num, la_den)) *
           IntArray::full(out_num, n + m - 1, poly_frac_sub_num_Z(la_num, la_den, lb_num, lb_den)) *
           IntArray::full(out_den, m + m - 1, poly_frac_sub_den_Z(la_den, lb_den))
*/
{
  int n = a->num_deg;
  int m = a->den_deg;
  poly_mul(tmp1, a->num, n, b->den, m);
  poly_mul(tmp2, b->num, n, a->den, m);
  poly_sub(out->num, tmp1, tmp2, n + m - 1);
  poly_mul(out->den, a->den, m, b->den, m);
  out->num_deg = n + m - 1;
  out->den_deg = m + m - 1;
}

void poly_frac_mul(struct rat_poly *out,
                   struct rat_poly *a, struct rat_poly *b)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den n m la_num la_den lb_num lb_den
    Require out != 0 && a != 0 && b != 0 &&
            1 <= n && 1 <= m &&
            n + n - 1 < INT_MAX && m + m - 1 < INT_MAX &&
            Zlength(la_num) == n && Zlength(lb_num) == n &&
            Zlength(la_den) == m && Zlength(lb_den) == m &&
            poly_nonzero_Z(la_den) && poly_nonzero_Z(lb_den) &&
            store(&(out->num), int*, out_num) *
            store(&(out->num_deg), int, old_out_num_deg) *
            store(&(out->den), int*, out_den) *
            store(&(out->den_deg), int, old_out_den_deg) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, n) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, m) *
            store(&(b->num), int*, b_num) *
            store(&(b->num_deg), int, n) *
            store(&(b->den), int*, b_den) *
            store(&(b->den_deg), int, m) *
            IntArray::full(a_num, n, la_num) *
            IntArray::full(a_den, m, la_den) *
            IntArray::full(b_num, n, lb_num) *
            IntArray::full(b_den, m, lb_den) *
            IntArray::undef_full(out_num, n + n - 1) *
            IntArray::undef_full(out_den, m + m - 1) &&
            (forall (k: Z), 0 <= k && k < n + n - 1 =>
                INT_MIN <= poly_mul_Z(la_num, lb_num)[k] &&
                poly_mul_Z(la_num, lb_num)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < n =>
                INT_MIN <= la_num[i] * lb_num[j] && la_num[i] * lb_num[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < n =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_num, lb_num, i, j)[i + j] + la_num[i] * lb_num[j] &&
                poly_mul_cell_prefix_Z(la_num, lb_num, i, j)[i + j] + la_num[i] * lb_num[j] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < m + m - 1 =>
                INT_MIN <= poly_mul_Z(la_den, lb_den)[k] &&
                poly_mul_Z(la_den, lb_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < m =>
                INT_MIN <= la_den[i] * lb_den[j] && la_den[i] * lb_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_den, lb_den, i, j)[i + j] + la_den[i] * lb_den[j] &&
                poly_mul_cell_prefix_Z(la_den, lb_den, i, j)[i + j] + la_den[i] * lb_den[j] <= INT_MAX)
    Ensure poly_frac_mul_spec_R
             (la_num, la_den, lb_num, lb_den,
              poly_frac_mul_num_Z(la_num, lb_num),
              poly_frac_mul_den_Z(la_den, lb_den)) &&
           store(&(out->num), int*, out_num) *
           store(&(out->num_deg), int, n + n - 1) *
           store(&(out->den), int*, out_den) *
           store(&(out->den_deg), int, m + m - 1) *
           store(&(a->num), int*, a_num) *
           store(&(a->num_deg), int, n) *
           store(&(a->den), int*, a_den) *
           store(&(a->den_deg), int, m) *
           store(&(b->num), int*, b_num) *
           store(&(b->num_deg), int, n) *
           store(&(b->den), int*, b_den) *
           store(&(b->den_deg), int, m) *
           IntArray::full(a_num, n, la_num) *
           IntArray::full(a_den, m, la_den) *
           IntArray::full(b_num, n, lb_num) *
           IntArray::full(b_den, m, lb_den) *
           IntArray::full(out_num, n + n - 1, poly_frac_mul_num_Z(la_num, lb_num)) *
           IntArray::full(out_den, m + m - 1, poly_frac_mul_den_Z(la_den, lb_den))
*/
{
  int n = a->num_deg;
  int m = a->den_deg;
  poly_mul(out->num, a->num, n, b->num, n);
  poly_mul(out->den, a->den, m, b->den, m);
  out->num_deg = n + n - 1;
  out->den_deg = m + m - 1;
}

void poly_frac_div(struct rat_poly *out,
                   struct rat_poly *a, struct rat_poly *b)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den n m la_num la_den lb_num lb_den
    Require out != 0 && a != 0 && b != 0 &&
            1 <= n && 1 <= m &&
            n + m - 1 < INT_MAX && m + n - 1 < INT_MAX &&
            Zlength(la_num) == n && Zlength(lb_num) == n &&
            Zlength(la_den) == m && Zlength(lb_den) == m &&
            poly_nonzero_Z(la_den) && poly_nonzero_Z(lb_den) && poly_nonzero_Z(lb_num) &&
            store(&(out->num), int*, out_num) *
            store(&(out->num_deg), int, old_out_num_deg) *
            store(&(out->den), int*, out_den) *
            store(&(out->den_deg), int, old_out_den_deg) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, n) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, m) *
            store(&(b->num), int*, b_num) *
            store(&(b->num_deg), int, n) *
            store(&(b->den), int*, b_den) *
            store(&(b->den_deg), int, m) *
            IntArray::full(a_num, n, la_num) *
            IntArray::full(a_den, m, la_den) *
            IntArray::full(b_num, n, lb_num) *
            IntArray::full(b_den, m, lb_den) *
            IntArray::undef_full(out_num, n + m - 1) *
            IntArray::undef_full(out_den, m + n - 1) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(la_num, lb_den)[k] &&
                poly_mul_Z(la_num, lb_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= la_num[i] * lb_den[j] && la_num[i] * lb_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_num, lb_den, i, j)[i + j] + la_num[i] * lb_den[j] &&
                poly_mul_cell_prefix_Z(la_num, lb_den, i, j)[i + j] + la_num[i] * lb_den[j] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < m + n - 1 =>
                INT_MIN <= poly_mul_Z(la_den, lb_num)[k] &&
                poly_mul_Z(la_den, lb_num)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < n =>
                INT_MIN <= la_den[i] * lb_num[j] && la_den[i] * lb_num[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < n =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_den, lb_num, i, j)[i + j] + la_den[i] * lb_num[j] &&
                poly_mul_cell_prefix_Z(la_den, lb_num, i, j)[i + j] + la_den[i] * lb_num[j] <= INT_MAX)
    Ensure poly_frac_div_spec_R
             (la_num, la_den, lb_num, lb_den,
              poly_frac_div_num_Z(la_num, lb_den),
              poly_frac_div_den_Z(la_den, lb_num)) &&
           store(&(out->num), int*, out_num) *
           store(&(out->num_deg), int, n + m - 1) *
           store(&(out->den), int*, out_den) *
           store(&(out->den_deg), int, m + n - 1) *
           store(&(a->num), int*, a_num) *
           store(&(a->num_deg), int, n) *
           store(&(a->den), int*, a_den) *
           store(&(a->den_deg), int, m) *
           store(&(b->num), int*, b_num) *
           store(&(b->num_deg), int, n) *
           store(&(b->den), int*, b_den) *
           store(&(b->den_deg), int, m) *
           IntArray::full(a_num, n, la_num) *
           IntArray::full(a_den, m, la_den) *
           IntArray::full(b_num, n, lb_num) *
           IntArray::full(b_den, m, lb_den) *
           IntArray::full(out_num, n + m - 1, poly_frac_div_num_Z(la_num, lb_den)) *
           IntArray::full(out_den, m + n - 1, poly_frac_div_den_Z(la_den, lb_num))
*/
{
  int n = a->num_deg;
  int m = a->den_deg;
  poly_mul(out->num, a->num, n, b->den, m);
  poly_mul(out->den, a->den, m, b->num, n);
  out->num_deg = n + m - 1;
  out->den_deg = m + n - 1;
}

int rat_poly_is_zero(struct rat_poly *p)
/*@ With num_ptr den_ptr n m lnum lden
    Require p != 0 &&
            0 <= n && 0 <= m &&
            n < INT_MAX && m < INT_MAX &&
            Zlength(lnum) == n && Zlength(lden) == m &&
            store(&(p->num), int*, num_ptr) *
            store(&(p->num_deg), int, n) *
            store(&(p->den), int*, den_ptr) *
            store(&(p->den_deg), int, m) *
            IntArray::full(num_ptr, n, lnum) *
            IntArray::full(den_ptr, m, lden)
    Ensure store(&(p->num), int*, num_ptr) *
           store(&(p->num_deg), int, n) *
           store(&(p->den), int*, den_ptr) *
           store(&(p->den_deg), int, m) *
           IntArray::full(num_ptr, n, lnum) *
           IntArray::full(den_ptr, m, lden) &&
           0 <= __return && __return <= 1 &&
           ((__return == 1 && poly_zero_Z(lnum)) ||
            (__return == 0 && poly_nonzero_Z(lnum)))
*/
{
  return poly_is_zero(p->num, p->num_deg);
}

int rat_poly_equal(struct rat_poly *tmp, int *sub_tmp1, int *sub_tmp2,
                   struct rat_poly *a, struct rat_poly *b)
/*@ With tmp_num tmp_den old_tmp_num_deg old_tmp_den_deg
         a_num a_den b_num b_den n m la_num la_den lb_num lb_den
    Require tmp != 0 && a != 0 && b != 0 &&
            1 <= n && 1 <= m &&
            n + m - 1 < INT_MAX && m + m - 1 < INT_MAX &&
            Zlength(la_num) == n && Zlength(lb_num) == n &&
            Zlength(la_den) == m && Zlength(lb_den) == m &&
            poly_nonzero_Z(la_den) && poly_nonzero_Z(lb_den) &&
            store(&(tmp->num), int*, tmp_num) *
            store(&(tmp->num_deg), int, old_tmp_num_deg) *
            store(&(tmp->den), int*, tmp_den) *
            store(&(tmp->den_deg), int, old_tmp_den_deg) *
            store(&(a->num), int*, a_num) *
            store(&(a->num_deg), int, n) *
            store(&(a->den), int*, a_den) *
            store(&(a->den_deg), int, m) *
            store(&(b->num), int*, b_num) *
            store(&(b->num_deg), int, n) *
            store(&(b->den), int*, b_den) *
            store(&(b->den_deg), int, m) *
            IntArray::full(a_num, n, la_num) *
            IntArray::full(a_den, m, la_den) *
            IntArray::full(b_num, n, lb_num) *
            IntArray::full(b_den, m, lb_den) *
            IntArray::undef_full(sub_tmp1, n + m - 1) *
            IntArray::undef_full(sub_tmp2, n + m - 1) *
            IntArray::undef_full(tmp_num, n + m - 1) *
            IntArray::undef_full(tmp_den, m + m - 1) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(la_num, lb_den)[k] &&
                poly_mul_Z(la_num, lb_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= la_num[i] * lb_den[j] && la_num[i] * lb_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_num, lb_den, i, j)[i + j] + la_num[i] * lb_den[j] &&
                poly_mul_cell_prefix_Z(la_num, lb_den, i, j)[i + j] + la_num[i] * lb_den[j] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(lb_num, la_den)[k] &&
                poly_mul_Z(lb_num, la_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= lb_num[i] * la_den[j] && lb_num[i] * la_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < n && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(lb_num, la_den, i, j)[i + j] + lb_num[i] * la_den[j] &&
                poly_mul_cell_prefix_Z(lb_num, la_den, i, j)[i + j] + lb_num[i] * la_den[j] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < n + m - 1 =>
                INT_MIN <= poly_mul_Z(la_num, lb_den)[k] - poly_mul_Z(lb_num, la_den)[k] &&
                poly_mul_Z(la_num, lb_den)[k] - poly_mul_Z(lb_num, la_den)[k] <= INT_MAX) &&
            (forall (k: Z), 0 <= k && k < m + m - 1 =>
                INT_MIN <= poly_mul_Z(la_den, lb_den)[k] &&
                poly_mul_Z(la_den, lb_den)[k] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < m =>
                INT_MIN <= la_den[i] * lb_den[j] && la_den[i] * lb_den[j] <= INT_MAX) &&
            (forall (i: Z), forall (j: Z),
                0 <= i && i < m && 0 <= j && j < m =>
                INT_MIN <= poly_mul_cell_prefix_Z(la_den, lb_den, i, j)[i + j] + la_den[i] * lb_den[j] &&
                poly_mul_cell_prefix_Z(la_den, lb_den, i, j)[i + j] + la_den[i] * lb_den[j] <= INT_MAX)
    Ensure store(&(tmp->num), int*, tmp_num) *
           store(&(tmp->num_deg), int, n + m - 1) *
           store(&(tmp->den), int*, tmp_den) *
           store(&(tmp->den_deg), int, m + m - 1) *
           store(&(a->num), int*, a_num) *
           store(&(a->num_deg), int, n) *
           store(&(a->den), int*, a_den) *
           store(&(a->den_deg), int, m) *
           store(&(b->num), int*, b_num) *
           store(&(b->num_deg), int, n) *
           store(&(b->den), int*, b_den) *
           store(&(b->den_deg), int, m) *
           IntArray::full(a_num, n, la_num) *
           IntArray::full(a_den, m, la_den) *
           IntArray::full(b_num, n, lb_num) *
           IntArray::full(b_den, m, lb_den) *
           IntArray::full(sub_tmp1, n + m - 1, poly_mul_Z(la_num, lb_den)) *
           IntArray::full(sub_tmp2, n + m - 1, poly_mul_Z(lb_num, la_den)) *
           IntArray::full(tmp_num, n + m - 1, poly_frac_sub_num_Z(la_num, la_den, lb_num, lb_den)) *
           IntArray::full(tmp_den, m + m - 1, poly_frac_sub_den_Z(la_den, lb_den)) &&
           0 <= __return && __return <= 1 &&
           ((__return == 1 && rat_poly_eq_Z(la_num, la_den, lb_num, lb_den)) ||
            (__return == 0 && poly_nonzero_Z(poly_frac_sub_num_Z(la_num, la_den, lb_num, lb_den))))
*/
{
  poly_frac_sub(tmp, sub_tmp1, sub_tmp2, a, b);
  return poly_is_zero(tmp->num, tmp->num_deg);
}

