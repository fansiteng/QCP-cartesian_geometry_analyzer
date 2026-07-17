#include "int_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib */

/*@ Extern Coq (poly_add_Z : list Z -> list Z -> list Z)
               (poly_sub_Z : list Z -> list Z -> list Z)
               (poly_mul_Z : list Z -> list Z -> list Z)
               (poly_add_spec_R : list Z -> list Z -> list Z -> Prop)
               (poly_sub_spec_R : list Z -> list Z -> list Z -> Prop)
               (poly_mul_spec_R : list Z -> list Z -> list Z -> Prop)
               (poly_mul_prefix_Z : list Z -> list Z -> Z -> list Z)
               (poly_mul_cell_prefix_Z : list Z -> list Z -> Z -> Z -> list Z)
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
*/
{
  int i;
  /*@ Inv Assert
      exists l3,
      0 <= i && i <= n@pre &&
      a == a@pre && b == b@pre && c == c@pre && n == n@pre &&
      Zlength(l1) == n@pre && Zlength(l2) == n@pre &&
      (forall (k: Z), 0 <= k && k < n@pre =>
          INT_MIN <= l1[k] + l2[k] && l1[k] + l2[k] <= INT_MAX) &&
      Zlength(l3) == i &&
      (forall (k: Z), 0 <= k && k < i => l3[k] == l1[k] + l2[k]) &&
      IntArray::seg(c@pre, 0, i, l3) *
      IntArray::undef_seg(c@pre, i, n@pre) *
      IntArray::full(a, n@pre, l1) *
      IntArray::full(b, n@pre, l2)
  */
  for (i = 0; i < n; ++i) {
    c[i] = a[i] + b[i];
  }
}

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
*/
{
  int i;
  /*@ Inv Assert
      exists l3,
      0 <= i && i <= n@pre &&
      a == a@pre && b == b@pre && c == c@pre && n == n@pre &&
      Zlength(l1) == n@pre && Zlength(l2) == n@pre &&
      (forall (k: Z), 0 <= k && k < n@pre =>
          INT_MIN <= l1[k] - l2[k] && l1[k] - l2[k] <= INT_MAX) &&
      Zlength(l3) == i &&
      (forall (k: Z), 0 <= k && k < i => l3[k] == l1[k] - l2[k]) &&
      IntArray::seg(c@pre, 0, i, l3) *
      IntArray::undef_seg(c@pre, i, n@pre) *
      IntArray::full(a, n@pre, l1) *
      IntArray::full(b, n@pre, l2)
  */
  for (i = 0; i < n; ++i) {
    c[i] = a[i] - b[i];
  }
}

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
*/
{
  /*@ Inv Assert
      0 <= i && i <= n@pre + m@pre - 1 &&
      a == a@pre && b == b@pre && c == c@pre && n == n@pre && m == m@pre &&
      Zlength(l1) == n@pre && Zlength(l2) == m@pre &&
      1 <= n@pre && 1 <= m@pre && n@pre + m@pre - 1 < INT_MAX &&
      (forall (k: Z), 0 <= k && k < n@pre + m@pre - 1 =>
          INT_MIN <= poly_mul_Z(l1, l2)[k] && poly_mul_Z(l1, l2)[k] <= INT_MAX) &&
      (forall (i0: Z), forall (j0: Z),
          0 <= i0 && i0 < n@pre && 0 <= j0 && j0 < m@pre =>
          INT_MIN <= l1[i0] * l2[j0] && l1[i0] * l2[j0] <= INT_MAX) &&
      (forall (i0: Z), forall (j0: Z),
          0 <= i0 && i0 < n@pre && 0 <= j0 && j0 < m@pre =>
          INT_MIN <= poly_mul_cell_prefix_Z(l1, l2, i0, j0)[i0 + j0] + l1[i0] * l2[j0] &&
          poly_mul_cell_prefix_Z(l1, l2, i0, j0)[i0 + j0] + l1[i0] * l2[j0] <= INT_MAX) &&
      IntArray::seg(c@pre, 0, i, zeros(i)) *
      IntArray::undef_seg(c@pre, i, n@pre + m@pre - 1) *
      IntArray::full(a, n@pre, l1) *
      IntArray::full(b, m@pre, l2)
  */
  for (int i = 0; i < n + m - 1; ++i) {
    c[i] = 0;
  }

  /*@ Inv Assert
      0 <= i && i <= n@pre &&
      a == a@pre && b == b@pre && c == c@pre && n == n@pre && m == m@pre &&
      Zlength(l1) == n@pre && Zlength(l2) == m@pre &&
      1 <= n@pre && 1 <= m@pre && n@pre + m@pre - 1 < INT_MAX &&
      (forall (k: Z), 0 <= k && k < n@pre + m@pre - 1 =>
          INT_MIN <= poly_mul_Z(l1, l2)[k] && poly_mul_Z(l1, l2)[k] <= INT_MAX) &&
      (forall (i0: Z), forall (j0: Z),
          0 <= i0 && i0 < n@pre && 0 <= j0 && j0 < m@pre =>
          INT_MIN <= l1[i0] * l2[j0] && l1[i0] * l2[j0] <= INT_MAX) &&
      (forall (i0: Z), forall (j0: Z),
          0 <= i0 && i0 < n@pre && 0 <= j0 && j0 < m@pre =>
          INT_MIN <= poly_mul_cell_prefix_Z(l1, l2, i0, j0)[i0 + j0] + l1[i0] * l2[j0] &&
          poly_mul_cell_prefix_Z(l1, l2, i0, j0)[i0 + j0] + l1[i0] * l2[j0] <= INT_MAX) &&
      IntArray::full(a, n@pre, l1) *
      IntArray::full(b, m@pre, l2) *
      IntArray::full(c, n@pre + m@pre - 1, poly_mul_prefix_Z(l1, l2, i))
  */
  for (int i = 0; i < n; ++i) {
    /*@ Inv Assert
        0 <= j && j <= m@pre &&
        0 <= i && i < n@pre &&
        0 <= i + j && i + j <= n@pre + m@pre - 1 &&
        a == a@pre && b == b@pre && c == c@pre && n == n@pre && m == m@pre &&
        Zlength(l1) == n@pre && Zlength(l2) == m@pre &&
        1 <= n@pre && 1 <= m@pre && n@pre + m@pre - 1 < INT_MAX &&
        (forall (k: Z), 0 <= k && k < n@pre + m@pre - 1 =>
            INT_MIN <= poly_mul_Z(l1, l2)[k] && poly_mul_Z(l1, l2)[k] <= INT_MAX) &&
        (forall (i0: Z), forall (j0: Z),
            0 <= i0 && i0 < n@pre && 0 <= j0 && j0 < m@pre =>
            INT_MIN <= l1[i0] * l2[j0] && l1[i0] * l2[j0] <= INT_MAX) &&
        (forall (i0: Z), forall (j0: Z),
            0 <= i0 && i0 < n@pre && 0 <= j0 && j0 < m@pre =>
            INT_MIN <= poly_mul_cell_prefix_Z(l1, l2, i0, j0)[i0 + j0] + l1[i0] * l2[j0] &&
            poly_mul_cell_prefix_Z(l1, l2, i0, j0)[i0 + j0] + l1[i0] * l2[j0] <= INT_MAX) &&
        IntArray::full(a, n@pre, l1) *
        IntArray::full(b, m@pre, l2) *
        IntArray::full(c, n@pre + m@pre - 1, poly_mul_cell_prefix_Z(l1, l2, i, j))
    */
    for (int j = 0; j < m; ++j) {
      c[i + j] = c[i + j] + a[i] * b[j];
    }
  }
} 
