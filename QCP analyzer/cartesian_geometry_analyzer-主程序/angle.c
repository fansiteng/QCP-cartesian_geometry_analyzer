#include "int_array_def.h"
#include "rat_geo_def.h"
#include "rat_poly_ops.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib */
/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.angle_frame_lib */

/*@ Extern Coq (poly_add_Z : list Z -> list Z -> list Z)
               (poly_sub_Z : list Z -> list Z -> list Z)
               (poly_mul_Z : list Z -> list Z -> list Z)
               (poly_nonzero_Z : list Z -> Prop)
               (poly_zero_Z : list Z -> Prop)
               (poly_frac_add_num_Z : list Z -> list Z -> list Z -> list Z -> list Z)
               (poly_frac_add_den_Z : list Z -> list Z -> list Z)
               (poly_frac_add_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_add_int_safe_Z : list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_sub_num_Z : list Z -> list Z -> list Z -> list Z -> list Z)
               (poly_frac_sub_den_Z : list Z -> list Z -> list Z)
               (poly_frac_sub_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_sub_int_safe_Z : list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_mul_num_Z : list Z -> list Z -> list Z)
               (poly_frac_mul_den_Z : list Z -> list Z -> list Z)
               (poly_frac_mul_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_mul_int_safe_Z : list Z -> list Z -> list Z -> list Z -> Prop)
               (rat_poly_store_Z : Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Assertion)
               (rat_poly_store_undef_Z : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Assertion)
               (rat_angle_store_Z :
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> Assertion)
               (rat_angle_store_undef_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Assertion)
               (rat_line_store_Z :
                  Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (rat_poly_pair_wf_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (line_angle_dims_ok_Z : Z -> Z -> Prop)
               (line_angle_input_wf_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (line_det_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z)
               (line_det_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z)
               (line_dot_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z)
               (line_dot_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z)
               (line_det_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (line_dot_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (line_angle_all_int_safe_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Prop)
               (line_angle_result_ok_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Prop)
               (line_angle_tmpbuf_undef_Z :
                  Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z ->
                  Assertion)
*/
/*@ include strategies "rat_geo.strategies" */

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
;

void line_angle_impl(struct rat_line_angle_workspace *ws,
                     struct rat_line *l1,
                     struct rat_line *l2)
/*@ With out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg
         out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg
         tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg
         tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg
         sub_tmp1 sub_tmp2
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den
         n m
         la1_num la1_den lb1_num lb1_den lc1_num lc1_den
         la2_num la2_den lb2_num lb2_den lc2_num lc2_den
    Require ws != 0 && l1 != 0 && l2 != 0 &&
            &(ws->out.det) != 0 &&
            &(ws->out.dot) != 0 &&
            &(ws->tmp_mul1) != 0 &&
            &(ws->tmp_mul2) != 0 &&
            ws->sub_tmp1 != 0 &&
            ws->sub_tmp2 != 0 &&
            &(l1->A) != 0 && &(l1->B) != 0 && &(l1->C) != 0 &&
            &(l2->A) != 0 && &(l2->B) != 0 && &(l2->C) != 0 &&
            line_angle_dims_ok_Z(n, m) &&
            line_angle_input_wf_Z
              (la1_num, la1_den, lb1_num, lb1_den,
               la2_num, la2_den, lb2_num, lb2_den,
               n, m) &&
            line_det_call_ready_Z
              (la1_num, la1_den, lb1_num, lb1_den,
               la2_num, la2_den, lb2_num, lb2_den,
               n, m) &&
            line_dot_call_ready_Z
              (la1_num, la1_den, lb1_num, lb1_den,
               la2_num, la2_den, lb2_num, lb2_den,
               n, m) &&
            rat_poly_pair_wf_Z
              (poly_frac_mul_num_Z(la1_num, lb2_num),
               poly_frac_mul_den_Z(la1_den, lb2_den),
               poly_frac_mul_num_Z(la2_num, lb1_num),
               poly_frac_mul_den_Z(la2_den, lb1_den),
               2 * n - 1, 2 * m - 1) &&
            poly_frac_sub_int_safe_Z
              (poly_frac_mul_num_Z(la1_num, lb2_num),
               poly_frac_mul_den_Z(la1_den, lb2_den),
               poly_frac_mul_num_Z(la2_num, lb1_num),
               poly_frac_mul_den_Z(la2_den, lb1_den)) &&
            rat_poly_pair_wf_Z
              (poly_frac_mul_num_Z(la1_num, la2_num),
               poly_frac_mul_den_Z(la1_den, la2_den),
               poly_frac_mul_num_Z(lb1_num, lb2_num),
               poly_frac_mul_den_Z(lb1_den, lb2_den),
               2 * n - 1, 2 * m - 1) &&
            poly_frac_add_int_safe_Z
              (poly_frac_mul_num_Z(la1_num, la2_num),
               poly_frac_mul_den_Z(la1_den, la2_den),
               poly_frac_mul_num_Z(lb1_num, lb2_num),
               poly_frac_mul_den_Z(lb1_den, lb2_den)) &&
            line_angle_all_int_safe_Z
              (la1_num, la1_den, lb1_num, lb1_den,
               la2_num, la2_den, lb2_num, lb2_den) &&
            rat_angle_store_undef_Z
              (&(ws->out), out_det_num, out_det_den, out_dot_num, out_dot_den,
               old_out_det_num_deg, old_out_det_den_deg,
               old_out_dot_num_deg, old_out_dot_den_deg,
               2 * n + 2 * m - 3, 4 * m - 3,
               2 * n + 2 * m - 3, 4 * m - 3) *
            rat_poly_store_undef_Z
              (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
               old_tmp_mul1_num_deg, old_tmp_mul1_den_deg,
               2 * n - 1, 2 * m - 1) *
            rat_poly_store_undef_Z
              (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
               old_tmp_mul2_num_deg, old_tmp_mul2_den_deg,
               2 * n - 1, 2 * m - 1) *
            store(&(ws->sub_tmp1), int*, sub_tmp1) *
            store(&(ws->sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full(sub_tmp1, 2 * n + 2 * m - 3) *
            IntArray::undef_full(sub_tmp2, 2 * n + 2 * m - 3) *
            rat_line_store_Z
              (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
               n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
            rat_line_store_Z
              (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
               n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
    Ensure ws == ws@pre &&
           l1 == l1@pre &&
           l2 == l2@pre &&
           line_angle_result_ok_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den,
              line_det_num_Z
                (la1_num, la1_den, lb1_num, lb1_den,
                 la2_num, la2_den, lb2_num, lb2_den),
              line_det_den_Z
                (la1_num, la1_den, lb1_num, lb1_den,
                 la2_num, la2_den, lb2_num, lb2_den),
              line_dot_num_Z
                (la1_num, la1_den, lb1_num, lb1_den,
                 la2_num, la2_den, lb2_num, lb2_den),
              line_dot_den_Z
                (la1_num, la1_den, lb1_num, lb1_den,
                 la2_num, la2_den, lb2_num, lb2_den)) &&
           rat_angle_store_Z
             (&(ws@pre->out), out_det_num, out_det_den, out_dot_num, out_dot_den,
              2 * n + 2 * m - 3, 4 * m - 3,
              2 * n + 2 * m - 3, 4 * m - 3,
              line_det_num_Z
                (la1_num, la1_den, lb1_num, lb1_den,
                 la2_num, la2_den, lb2_num, lb2_den),
              line_det_den_Z
                (la1_num, la1_den, lb1_num, lb1_den,
                 la2_num, la2_den, lb2_num, lb2_den),
              line_dot_num_Z
                (la1_num, la1_den, lb1_num, lb1_den,
                 la2_num, la2_den, lb2_num, lb2_den),
              line_dot_den_Z
                (la1_num, la1_den, lb1_num, lb1_den,
                 la2_num, la2_den, lb2_num, lb2_den)) *
           rat_poly_store_undef_Z
             (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
              2 * n - 1, 2 * m - 1, 2 * n - 1, 2 * m - 1) *
           rat_poly_store_undef_Z
             (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
              2 * n - 1, 2 * m - 1, 2 * n - 1, 2 * m - 1) *
           store(&(ws->sub_tmp1), int*, ws->sub_tmp1) *
           store(&(ws->sub_tmp2), int*, ws->sub_tmp2) *
           IntArray::undef_full(ws->sub_tmp1, 2 * n + 2 * m - 3) *
           IntArray::undef_full(ws->sub_tmp2, 2 * n + 2 * m - 3) *
           rat_line_store_Z
             (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
              n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
           rat_line_store_Z
             (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
              n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
*/
{
  /*@ Assert
        ws == ws@pre &&
        l1 == l1@pre &&
        l2 == l2@pre &&
        &(ws->out.det) != 0 &&
        &(ws->out.dot) != 0 &&
        ws->sub_tmp1 != 0 &&
        ws->sub_tmp2 != 0 &&
        &(ws->tmp_mul1) != 0 &&
        &(ws->tmp_mul2) != 0 &&
        &(l1->A) != 0 &&
        &(l1->B) != 0 &&
        &(l2->A) != 0 &&
        &(l2->B) != 0 &&
        1 <= n &&
        1 <= m &&
        n + n - 1 < INT_MAX &&
        m + m - 1 < INT_MAX &&
        rat_poly_pair_wf_Z(la1_num, la1_den, lb2_num, lb2_den, n, m) &&
        rat_poly_store_undef_Z
          (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
           old_tmp_mul1_num_deg, old_tmp_mul1_den_deg,
           n + n - 1, m + m - 1) *
        rat_angle_store_undef_Z
          (&(ws->out), out_det_num, out_det_den, out_dot_num, out_dot_den,
           old_out_det_num_deg, old_out_det_den_deg,
           old_out_dot_num_deg, old_out_dot_den_deg,
           2 * n + 2 * m - 3, 4 * m - 3,
           2 * n + 2 * m - 3, 4 * m - 3) *
        rat_poly_store_undef_Z
          (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
           old_tmp_mul2_num_deg, old_tmp_mul2_den_deg,
           2 * n - 1, 2 * m - 1) *
        IntArray::undef_full(ws->sub_tmp1, 2 * n + 2 * m - 3) *
        IntArray::undef_full(ws->sub_tmp2, 2 * n + 2 * m - 3) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        line_angle_dims_ok_Z(n, m) &&
        line_angle_input_wf_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_det_call_ready_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_dot_call_ready_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_angle_all_int_safe_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den) &&
        poly_frac_mul_int_safe_Z(la1_num, la1_den, lb2_num, lb2_den)
  */
  poly_frac_mul(&(ws->tmp_mul1), &(l1->A), &(l2->B));

  /*@ Assert
        ws == ws@pre &&
        l1 == l1@pre &&
        l2 == l2@pre &&
        &(ws->out.det) != 0 &&
        &(ws->out.dot) != 0 &&
        ws->sub_tmp1 != 0 &&
        ws->sub_tmp2 != 0 &&
        &(ws->tmp_mul1) != 0 &&
        &(ws->tmp_mul2) != 0 &&
        &(l1->A) != 0 &&
        &(l2->A) != 0 &&
        &(l1->B) != 0 &&
        &(l2->B) != 0 &&
        1 <= n &&
        1 <= m &&
        n + n - 1 < INT_MAX &&
        m + m - 1 < INT_MAX &&
        rat_poly_pair_wf_Z(la2_num, la2_den, lb1_num, lb1_den, n, m) &&
        rat_poly_store_undef_Z
          (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
           old_tmp_mul2_num_deg, old_tmp_mul2_den_deg,
           n + n - 1, m + m - 1) *
        rat_poly_store_undef_Z
          (&(ws->out.det), out_det_num, out_det_den,
           old_out_det_num_deg, old_out_det_den_deg,
           2 * n + 2 * m - 3, 4 * m - 3) *
        rat_poly_store_undef_Z
          (&(ws->out.dot), out_dot_num, out_dot_den,
           old_out_dot_num_deg, old_out_dot_den_deg,
           2 * n + 2 * m - 3, 4 * m - 3) *
        IntArray::undef_full(ws->sub_tmp1, 2 * n + 2 * m - 3) *
        IntArray::undef_full(ws->sub_tmp2, 2 * n + 2 * m - 3) *
        rat_poly_store_Z
          (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
           n + n - 1, m + m - 1,
           poly_frac_mul_num_Z(la1_num, lb2_num),
           poly_frac_mul_den_Z(la1_den, lb2_den)) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        poly_frac_mul_int_safe_Z(la2_num, la2_den, lb1_num, lb1_den) &&
        line_angle_dims_ok_Z(n, m) &&
        line_angle_input_wf_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_det_call_ready_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_dot_call_ready_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_angle_all_int_safe_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den)
  */
  poly_frac_mul(&(ws->tmp_mul2), &(l2->A), &(l1->B));

  /*@ Assert
        ws == ws@pre &&
        l1 == l1@pre &&
        l2 == l2@pre &&
        &(ws->out.det) != 0 &&
        &(ws->out.dot) != 0 &&
        ws->sub_tmp1 != 0 &&
        ws->sub_tmp2 != 0 &&
        &(ws->tmp_mul1) != 0 &&
        &(ws->tmp_mul2) != 0 &&
        &(l1->A) != 0 &&
        &(l1->B) != 0 &&
        &(l2->A) != 0 &&
        &(l2->B) != 0 &&
        1 <= 2 * n - 1 &&
        1 <= 2 * m - 1 &&
        ((2 * n - 1) + (2 * m - 1) - 1) < INT_MAX &&
        ((2 * m - 1) + (2 * m - 1) - 1) < INT_MAX &&
        rat_poly_pair_wf_Z
          (poly_frac_mul_num_Z(la1_num, lb2_num),
           poly_frac_mul_den_Z(la1_den, lb2_den),
           poly_frac_mul_num_Z(la2_num, lb1_num),
           poly_frac_mul_den_Z(la2_den, lb1_den),
           2 * n - 1, 2 * m - 1) &&
        poly_frac_sub_int_safe_Z
          (poly_frac_mul_num_Z(la1_num, lb2_num),
           poly_frac_mul_den_Z(la1_den, lb2_den),
           poly_frac_mul_num_Z(la2_num, lb1_num),
           poly_frac_mul_den_Z(la2_den, lb1_den)) &&
        rat_poly_store_undef_Z
          (&(ws->out.det), out_det_num, out_det_den,
           old_out_det_num_deg, old_out_det_den_deg,
           ((2 * n - 1) + (2 * m - 1) - 1),
           ((2 * m - 1) + (2 * m - 1) - 1)) *
        rat_poly_store_Z
          (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
           2 * n - 1, 2 * m - 1,
           poly_frac_mul_num_Z(la1_num, lb2_num),
           poly_frac_mul_den_Z(la1_den, lb2_den)) *
        rat_poly_store_Z
          (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
           2 * n - 1, 2 * m - 1,
           poly_frac_mul_num_Z(la2_num, lb1_num),
           poly_frac_mul_den_Z(la2_den, lb1_den)) *
        IntArray::undef_full(ws->sub_tmp1, ((2 * n - 1) + (2 * m - 1) - 1)) *
        IntArray::undef_full(ws->sub_tmp2, ((2 * n - 1) + (2 * m - 1) - 1)) *
        rat_poly_store_undef_Z
          (&(ws->out.dot), out_dot_num, out_dot_den,
           old_out_dot_num_deg, old_out_dot_den_deg,
           2 * n + 2 * m - 3, 4 * m - 3) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
        &&
        line_angle_dims_ok_Z(n, m) &&
        line_angle_input_wf_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_det_call_ready_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_dot_call_ready_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_angle_all_int_safe_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den)
  */
  poly_frac_sub(&(ws->out.det), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp_mul1), &(ws->tmp_mul2));

  /*@ Assert
        ws == ws@pre &&
        l1 == l1@pre &&
        l2 == l2@pre &&
        &(ws->out.dot) != 0 &&
        ws->sub_tmp1 != 0 &&
        ws->sub_tmp2 != 0 &&
        &(ws->tmp_mul2) != 0 &&
        &(ws->tmp_mul1) != 0 &&
        &(l1->A) != 0 &&
        &(l1->B) != 0 &&
        &(l2->A) != 0 &&
        &(l2->B) != 0 &&
        1 <= n &&
        1 <= m &&
        n + n - 1 < INT_MAX &&
        m + m - 1 < INT_MAX &&
        rat_poly_pair_wf_Z(la1_num, la1_den, la2_num, la2_den, n, m) &&
        rat_poly_store_undef_Z
          (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
           n + n - 1, m + m - 1,
           n + n - 1, m + m - 1) *
        rat_poly_store_undef_Z
          (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
           n + n - 1, m + m - 1,
           n + n - 1, m + m - 1) *
        rat_poly_store_Z
          (&(ws->out.det), out_det_num, out_det_den,
           2 * n + 2 * m - 3, 4 * m - 3,
           line_det_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_det_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den)) *
        rat_poly_store_undef_Z
          (&(ws->out.dot), out_dot_num, out_dot_den,
           old_out_dot_num_deg, old_out_dot_den_deg,
           2 * n + 2 * m - 3, 4 * m - 3) *
        IntArray::undef_full(ws->sub_tmp1, 2 * n + 2 * m - 3) *
        IntArray::undef_full(ws->sub_tmp2, 2 * n + 2 * m - 3) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        poly_frac_mul_int_safe_Z(la1_num, la1_den, la2_num, la2_den) &&
        line_angle_dims_ok_Z(n, m) &&
        line_angle_input_wf_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_dot_call_ready_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_angle_all_int_safe_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den)
  */
  poly_frac_mul(&(ws->tmp_mul1), &(l1->A), &(l2->A));

  /*@ Assert
        ws == ws@pre &&
        l1 == l1@pre &&
        l2 == l2@pre &&
        &(ws->out.dot) != 0 &&
        ws->sub_tmp1 != 0 &&
        ws->sub_tmp2 != 0 &&
        &(ws->tmp_mul1) != 0 &&
        &(ws->tmp_mul2) != 0 &&
        &(l1->B) != 0 &&
        &(l2->B) != 0 &&
        1 <= n &&
        1 <= m &&
        n + n - 1 < INT_MAX &&
        m + m - 1 < INT_MAX &&
        rat_poly_pair_wf_Z(lb1_num, lb1_den, lb2_num, lb2_den, n, m) &&
        rat_poly_store_undef_Z
          (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
           n + n - 1, m + m - 1,
           n + n - 1, m + m - 1) *
        rat_poly_store_Z
          (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
           n + n - 1, m + m - 1,
           poly_frac_mul_num_Z(la1_num, la2_num),
           poly_frac_mul_den_Z(la1_den, la2_den)) *
        rat_poly_store_Z
          (&(ws->out.det), out_det_num, out_det_den,
           2 * n + 2 * m - 3, 4 * m - 3,
           line_det_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
             la2_num, la2_den, lb2_num, lb2_den),
           line_det_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den)) *
        rat_poly_store_undef_Z
          (&(ws->out.dot), out_dot_num, out_dot_den,
           old_out_dot_num_deg, old_out_dot_den_deg,
           2 * n + 2 * m - 3, 4 * m - 3) *
        IntArray::undef_full(ws->sub_tmp1, 2 * n + 2 * m - 3) *
        IntArray::undef_full(ws->sub_tmp2, 2 * n + 2 * m - 3) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        poly_frac_mul_int_safe_Z(lb1_num, lb1_den, lb2_num, lb2_den) &&
        line_angle_dims_ok_Z(n, m) &&
        line_angle_input_wf_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_dot_call_ready_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_angle_all_int_safe_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den)
  */
  poly_frac_mul(&(ws->tmp_mul2), &(l1->B), &(l2->B));

  /*@ Assert
        ws == ws@pre &&
        l1 == l1@pre &&
        l2 == l2@pre &&
        &(ws->out.dot) != 0 &&
        ws->sub_tmp1 != 0 &&
        ws->sub_tmp2 != 0 &&
        &(ws->tmp_mul1) != 0 &&
        &(ws->tmp_mul2) != 0 &&
        1 <= 2 * n - 1 &&
        1 <= 2 * m - 1 &&
        ((2 * n - 1) + (2 * m - 1) - 1) < INT_MAX &&
        ((2 * m - 1) + (2 * m - 1) - 1) < INT_MAX &&
        rat_poly_pair_wf_Z
          (poly_frac_mul_num_Z(la1_num, la2_num),
           poly_frac_mul_den_Z(la1_den, la2_den),
           poly_frac_mul_num_Z(lb1_num, lb2_num),
           poly_frac_mul_den_Z(lb1_den, lb2_den),
           2 * n - 1, 2 * m - 1) &&
        poly_frac_add_int_safe_Z
          (poly_frac_mul_num_Z(la1_num, la2_num),
           poly_frac_mul_den_Z(la1_den, la2_den),
           poly_frac_mul_num_Z(lb1_num, lb2_num),
           poly_frac_mul_den_Z(lb1_den, lb2_den)) &&
        rat_poly_store_undef_Z
          (&(ws->out.dot), out_dot_num, out_dot_den,
           old_out_dot_num_deg, old_out_dot_den_deg,
           ((2 * n - 1) + (2 * m - 1) - 1),
           ((2 * m - 1) + (2 * m - 1) - 1)) *
        rat_poly_store_Z
          (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
           2 * n - 1, 2 * m - 1,
           poly_frac_mul_num_Z(la1_num, la2_num),
           poly_frac_mul_den_Z(la1_den, la2_den)) *
        rat_poly_store_Z
          (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
           2 * n - 1, 2 * m - 1,
           poly_frac_mul_num_Z(lb1_num, lb2_num),
           poly_frac_mul_den_Z(lb1_den, lb2_den)) *
        IntArray::undef_full(ws->sub_tmp1, ((2 * n - 1) + (2 * m - 1) - 1)) *
        IntArray::undef_full(ws->sub_tmp2, ((2 * n - 1) + (2 * m - 1) - 1)) *
        rat_poly_store_Z
          (&(ws->out.det), out_det_num, out_det_den,
           2 * n + 2 * m - 3, 4 * m - 3,
           line_det_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_det_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den)) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
        &&
        line_angle_dims_ok_Z(n, m) &&
        line_angle_input_wf_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_dot_call_ready_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den,
           n, m) &&
        line_angle_all_int_safe_Z
          (la1_num, la1_den, lb1_num, lb1_den,
           la2_num, la2_den, lb2_num, lb2_den)
  */
  poly_frac_add(&(ws->out.dot), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp_mul1), &(ws->tmp_mul2));

  /*@ Assert
           ws == ws@pre &&
           l1 == l1@pre &&
           l2 == l2@pre &&
           line_angle_result_ok_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den,
           line_det_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_det_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_dot_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
              line_dot_den_Z
                (la1_num, la1_den, lb1_num, lb1_den,
                 la2_num, la2_den, lb2_num, lb2_den)) &&
           rat_angle_store_Z
             (&(ws->out), out_det_num, out_det_den, out_dot_num, out_dot_den,
              2 * n + 2 * m - 3, 4 * m - 3,
              2 * n + 2 * m - 3, 4 * m - 3,
              line_det_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_det_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_dot_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_dot_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den)) *
           rat_poly_store_undef_Z
             (&(ws@pre->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
              2 * n - 1, 2 * m - 1, 2 * n - 1, 2 * m - 1) *
           rat_poly_store_undef_Z
             (&(ws@pre->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
              2 * n - 1, 2 * m - 1, 2 * n - 1, 2 * m - 1) *
           store(&(ws@pre->sub_tmp1), int*, ws@pre->sub_tmp1) *
           store(&(ws@pre->sub_tmp2), int*, ws@pre->sub_tmp2) *
           IntArray::undef_full(ws@pre->sub_tmp1, 2 * n + 2 * m - 3) *
           IntArray::undef_full(ws@pre->sub_tmp2, 2 * n + 2 * m - 3) *
           rat_line_store_Z
             (l1@pre, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
              n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
           rat_line_store_Z
             (l2@pre, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
              n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
*/
  return;
}
