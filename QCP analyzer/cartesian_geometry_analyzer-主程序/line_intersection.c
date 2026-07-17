#include "int_array_def.h"
#include "rat_geo_def.h"
#include "rat_poly_ops.h"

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
               (poly_frac_div_num_Z : list Z -> list Z -> list Z)
               (poly_frac_div_den_Z : list Z -> list Z -> list Z)
               (poly_frac_div_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_div_int_safe_Z : list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_coeff_in_int_range_Z : list Z -> Prop)
               (rat_poly_store_Z : Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Assertion)
               (rat_poly_store_undef_Z : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Assertion)
               (poly_frac_sub_call_frame_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (poly_frac_div_call_frame_Z :
                  Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (rat_point_store_Z :
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> Assertion)
               (rat_point_store_undef_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Assertion)
               (rat_line_store_Z :
                  Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (rat_poly_pair_wf_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (rat_line_wf_Z : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (line_intersection_dims_ok_Z : Z -> Z -> Prop)
               (line_intersection_common_ctx_Z :
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Prop)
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
               (line_x_pre_wf_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (line_y_pre_wf_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (line_det_wf_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (line_intersection_den_nonzero_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (line_intersection_input_wf_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (line_x_pre_int_safe_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Prop)
               (line_y_pre_int_safe_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Prop)
               (line_det_int_safe_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Prop)
               (line_intersection_all_int_safe_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (line_intersection_before_xdiv_Z :
                  Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (line_intersection_before_ydiv_Z :
                  Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (line_intersection_xdiv_frame_Z :
                  Z -> Z -> Z ->
                  Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (line_intersection_ydiv_frame_Z :
                  Z -> Z -> Z ->
                  Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (line_intersection_result_frame_Z :
                  Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (line_x_pre_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (line_y_pre_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (line_det_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (line_x_div_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (line_y_div_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (line_intersection_coeff_in_range_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (line_intersection_result_ok_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Prop)
*/

struct rat_line rat_line_make(struct rat_poly A, struct rat_poly B, struct rat_poly C)
{
  struct rat_line out;
  out.A = A;
  out.B = B;
  out.C = C;
  return out;
}

void line_intersection_impl(struct rat_line_intersection_workspace *ws,
                            struct rat_line *l1, struct rat_line *l2)
/*@ With out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg
         out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg
         tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg
         tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg
         tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg
         tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
         tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg
         sub_tmp1 sub_tmp2
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den
         n m
         la1_num la1_den lb1_num lb1_den lc1_num lc1_den
         la2_num la2_den lb2_num lb2_den lc2_num lc2_den
    Require ws != 0 && l1 != 0 && l2 != 0 &&
            &(ws->tmp_mul1) != 0 &&
            &(ws->tmp_mul2) != 0 &&
            &(ws->tmp_x_pre) != 0 &&
            &(ws->tmp_y_pre) != 0 &&
            &(ws->tmp_det) != 0 &&
            sub_tmp1 != 0 &&
            sub_tmp2 != 0 &&
            &(ws->out.x) != 0 &&
            &(ws->out.y) != 0 &&
            &(l1->A) != 0 && &(l1->B) != 0 && &(l1->C) != 0 &&
            &(l2->A) != 0 && &(l2->B) != 0 && &(l2->C) != 0 &&
            line_intersection_dims_ok_Z(n, m) &&
            line_intersection_input_wf_Z
              (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
               la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den,
               n, m) &&
            line_intersection_all_int_safe_Z
              (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
               la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
            rat_point_store_undef_Z
              (&(ws->out), out_x_num, out_x_den, out_y_num, out_y_den,
               old_out_x_num_deg, old_out_x_den_deg,
               old_out_y_num_deg, old_out_y_den_deg,
               2 * n + 6 * m - 7, 2 * n + 6 * m - 7,
               2 * n + 6 * m - 7, 2 * n + 6 * m - 7) *
            rat_poly_store_undef_Z
              (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
               old_tmp_mul1_num_deg, old_tmp_mul1_den_deg,
               2 * n - 1, 2 * m - 1) *
            rat_poly_store_undef_Z
              (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
               old_tmp_mul2_num_deg, old_tmp_mul2_den_deg,
               2 * n - 1, 2 * m - 1) *
            rat_poly_store_undef_Z
              (&(ws->tmp_x_pre), tmp_x_pre_num, tmp_x_pre_den,
               old_tmp_x_pre_num_deg, old_tmp_x_pre_den_deg,
               2 * n + 2 * m - 3, 4 * m - 3) *
            rat_poly_store_undef_Z
              (&(ws->tmp_y_pre), tmp_y_pre_num, tmp_y_pre_den,
               old_tmp_y_pre_num_deg, old_tmp_y_pre_den_deg,
               2 * n + 2 * m - 3, 4 * m - 3) *
            rat_poly_store_undef_Z
              (&(ws->tmp_det), tmp_det_num, tmp_det_den,
               old_tmp_det_num_deg, old_tmp_det_den_deg,
               2 * n + 2 * m - 3, 4 * m - 3) *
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
    Ensure line_intersection_result_ok_Z
             (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
              la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den,
              line_intersection_x_num_Z
                (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
                 la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
              line_intersection_x_den_Z
                (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
                 la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
              line_intersection_y_num_Z
                (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
                 la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
              line_intersection_y_den_Z
                (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
                 la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)) &&
           rat_point_store_Z
             (&(ws->out), out_x_num, out_x_den, out_y_num, out_y_den,
              2 * n + 6 * m - 7, 2 * n + 6 * m - 7,
              2 * n + 6 * m - 7, 2 * n + 6 * m - 7,
              line_intersection_x_num_Z
                (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
                 la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
              line_intersection_x_den_Z
                (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
                 la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
              line_intersection_y_num_Z
                (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
                 la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
              line_intersection_y_den_Z
                (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
                 la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)) *
           rat_poly_store_undef_Z
             (&(ws->tmp_mul1), tmp_mul1_num, tmp_mul1_den,
              2 * n - 1, 2 * m - 1, 2 * n - 1, 2 * m - 1) *
           rat_poly_store_undef_Z
             (&(ws->tmp_mul2), tmp_mul2_num, tmp_mul2_den,
              2 * n - 1, 2 * m - 1, 2 * n - 1, 2 * m - 1) *
           rat_poly_store_undef_Z
             (&(ws->tmp_x_pre), tmp_x_pre_num, tmp_x_pre_den,
              2 * n + 2 * m - 3, 4 * m - 3,
              2 * n + 2 * m - 3, 4 * m - 3) *
           rat_poly_store_undef_Z
             (&(ws->tmp_y_pre), tmp_y_pre_num, tmp_y_pre_den,
              2 * n + 2 * m - 3, 4 * m - 3,
              2 * n + 2 * m - 3, 4 * m - 3) *
           rat_poly_store_undef_Z
             (&(ws->tmp_det), tmp_det_num, tmp_det_den,
              2 * n + 2 * m - 3, 4 * m - 3,
              2 * n + 2 * m - 3, 4 * m - 3) *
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
  struct rat_point *out = &(ws->out);
  struct rat_poly *tmp_mul1 = &(ws->tmp_mul1);
  struct rat_poly *tmp_mul2 = &(ws->tmp_mul2);
  struct rat_poly *tmp_x_pre = &(ws->tmp_x_pre);
  struct rat_poly *tmp_y_pre = &(ws->tmp_y_pre);
  struct rat_poly *tmp_det = &(ws->tmp_det);
  struct rat_poly *out_x = &(out->x);
  struct rat_poly *out_y = &(out->y);
  struct rat_poly *l1_A = &(l1->A);
  struct rat_poly *l1_B = &(l1->B);
  struct rat_poly *l1_C = &(l1->C);
  struct rat_poly *l2_A = &(l2->A);
  struct rat_poly *l2_B = &(l2->B);
  struct rat_poly *l2_C = &(l2->C);

  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        tmp_mul1 == &(ws->tmp_mul1) &&
        l1_B == &(l1->B) &&
        l2_C == &(l2->C) &&
        tmp_mul1 != 0 && l1_B != 0 && l2_C != 0 &&
        poly_frac_mul_call_ready_Z(lb1_num, lb1_den, lc2_num, lc2_den, n, m) &&
        line_intersection_init_frame_Z
          (ws, l1, l2,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_x_pre_num, tmp_x_pre_den,
           tmp_y_pre_num, tmp_y_pre_den,
           tmp_det_num, tmp_det_den,
           ws->sub_tmp1, ws->sub_tmp2,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           old_tmp_x_pre_num_deg, old_tmp_x_pre_den_deg,
           old_tmp_y_pre_num_deg, old_tmp_y_pre_den_deg,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) *
        rat_poly_store_undef_Z
          (tmp_mul2, tmp_mul2_num, tmp_mul2_den,
           old_tmp_mul2_num_deg, old_tmp_mul2_den_deg,
           n + n - 1, m + m - 1) *
        rat_poly_store_undef_Z
          (tmp_mul1, tmp_mul1_num, tmp_mul1_den,
           old_tmp_mul1_num_deg, old_tmp_mul1_den_deg,
           n + n - 1, m + m - 1) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_mul(tmp_mul1, l1_B, l2_C);
  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        tmp_mul2 == &(ws->tmp_mul2) &&
        l2_B == &(l2->B) &&
        l1_C == &(l1->C) &&
        tmp_mul2 != 0 && l2_B != 0 && l1_C != 0 &&
        poly_frac_mul_call_ready_Z(lb2_num, lb2_den, lc1_num, lc1_den, n, m) &&
        line_intersection_init_frame_Z
          (ws, l1, l2,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_x_pre_num, tmp_x_pre_den,
           tmp_y_pre_num, tmp_y_pre_den,
           tmp_det_num, tmp_det_den,
           ws->sub_tmp1, ws->sub_tmp2,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           old_tmp_x_pre_num_deg, old_tmp_x_pre_den_deg,
           old_tmp_y_pre_num_deg, old_tmp_y_pre_den_deg,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) *
        rat_poly_store_undef_Z
          (tmp_mul2, tmp_mul2_num, tmp_mul2_den,
           old_tmp_mul2_num_deg, old_tmp_mul2_den_deg,
           n + n - 1, m + m - 1) *
        rat_poly_store_Z
          (tmp_mul1, tmp_mul1_num, tmp_mul1_den,
           n + n - 1, m + m - 1,
           poly_frac_mul_num_Z(lb1_num, lc2_num),
           poly_frac_mul_den_Z(lb1_den, lc2_den)) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_mul(tmp_mul2, l2_B, l1_C);
  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        tmp_x_pre == &(ws->tmp_x_pre) &&
        tmp_mul1 == &(ws->tmp_mul1) &&
        tmp_mul2 == &(ws->tmp_mul2) &&
        tmp_x_pre != 0 && tmp_mul1 != 0 && tmp_mul2 != 0 &&
        sub_tmp1 != 0 && sub_tmp2 != 0 &&
        poly_frac_sub_call_ready_Z
          (poly_frac_mul_num_Z(lb1_num, lc2_num),
           poly_frac_mul_den_Z(lb1_den, lc2_den),
           poly_frac_mul_num_Z(lb2_num, lc1_num),
           poly_frac_mul_den_Z(lb2_den, lc1_den),
           2 * n - 1, 2 * m - 1) &&
        poly_frac_sub_call_frame_Z
          (&(ws->tmp_x_pre), ws->sub_tmp1, ws->sub_tmp2,
           tmp_mul1, tmp_mul2,
           tmp_x_pre_num, tmp_x_pre_den,
           tmp_mul1_num, tmp_mul1_den, tmp_mul2_num, tmp_mul2_den,
           old_tmp_x_pre_num_deg, old_tmp_x_pre_den_deg,
           2 * n - 1, 2 * m - 1,
           poly_frac_mul_num_Z(lb1_num, lc2_num),
           poly_frac_mul_den_Z(lb1_den, lc2_den),
           poly_frac_mul_num_Z(lb2_num, lc1_num),
           poly_frac_mul_den_Z(lb2_den, lc1_den)) *
        line_intersection_xpre_frame_Z
          (ws, l1, l2,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_y_pre_num, tmp_y_pre_den, tmp_det_num, tmp_det_den,
           ws->sub_tmp1, ws->sub_tmp2,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           old_tmp_y_pre_num_deg, old_tmp_y_pre_den_deg,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_sub(&(ws->tmp_x_pre), ws->sub_tmp1, ws->sub_tmp2,
                tmp_mul1, tmp_mul2);

  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        tmp_mul1 == &(ws->tmp_mul1) &&
        l1_C == &(l1->C) &&
        l2_A == &(l2->A) &&
        tmp_mul1 != 0 && l1_C != 0 && l2_A != 0 &&
        poly_frac_mul_call_ready_Z(lc1_num, lc1_den, la2_num, la2_den, n, m) &&
        line_intersection_xpre_frame_Z
          (ws, l1, l2,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_y_pre_num, tmp_y_pre_den, tmp_det_num, tmp_det_den,
           ws->sub_tmp1, ws->sub_tmp2,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           old_tmp_y_pre_num_deg, old_tmp_y_pre_den_deg,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) *
        IntArray::undef_full(ws->sub_tmp1, 2 * n + 2 * m - 3) *
        IntArray::undef_full(ws->sub_tmp2, 2 * n + 2 * m - 3) *
        rat_poly_store_undef_Z
          (tmp_mul2, tmp_mul2_num, tmp_mul2_den,
           n + n - 1, m + m - 1,
           n + n - 1, m + m - 1) *
        rat_poly_store_undef_Z
          (tmp_mul1, tmp_mul1_num, tmp_mul1_den,
           n + n - 1, m + m - 1,
           n + n - 1, m + m - 1) *
        rat_poly_store_Z
          (tmp_x_pre, tmp_x_pre_num, tmp_x_pre_den,
           2 * n + 2 * m - 3, 4 * m - 3,
           line_x_pre_num_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_x_pre_den_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den)) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_mul(tmp_mul1, l1_C, l2_A);
  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        tmp_mul2 == &(ws->tmp_mul2) &&
        l2_C == &(l2->C) &&
        l1_A == &(l1->A) &&
        tmp_mul2 != 0 && l2_C != 0 && l1_A != 0 &&
        poly_frac_mul_call_ready_Z(lc2_num, lc2_den, la1_num, la1_den, n, m) &&
        line_intersection_xpre_frame_Z
          (ws, l1, l2,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_y_pre_num, tmp_y_pre_den, tmp_det_num, tmp_det_den,
           ws->sub_tmp1, ws->sub_tmp2,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           old_tmp_y_pre_num_deg, old_tmp_y_pre_den_deg,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) *
        IntArray::undef_full(ws->sub_tmp1, 2 * n + 2 * m - 3) *
        IntArray::undef_full(ws->sub_tmp2, 2 * n + 2 * m - 3) *
        rat_poly_store_undef_Z
          (tmp_mul2, tmp_mul2_num, tmp_mul2_den,
           n + n - 1, m + m - 1,
           n + n - 1, m + m - 1) *
        rat_poly_store_Z
          (tmp_x_pre, tmp_x_pre_num, tmp_x_pre_den,
           2 * n + 2 * m - 3, 4 * m - 3,
           line_x_pre_num_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_x_pre_den_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den)) *
        rat_poly_store_Z
          (tmp_mul1, tmp_mul1_num, tmp_mul1_den,
           n + n - 1, m + m - 1,
           poly_frac_mul_num_Z(lc1_num, la2_num),
           poly_frac_mul_den_Z(lc1_den, la2_den)) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_mul(tmp_mul2, l2_C, l1_A);
  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        tmp_y_pre == &(ws->tmp_y_pre) &&
        tmp_mul1 == &(ws->tmp_mul1) &&
        tmp_mul2 == &(ws->tmp_mul2) &&
        tmp_y_pre != 0 && tmp_mul1 != 0 && tmp_mul2 != 0 &&
        sub_tmp1 != 0 && sub_tmp2 != 0 &&
        poly_frac_sub_call_ready_Z
          (poly_frac_mul_num_Z(lc1_num, la2_num),
           poly_frac_mul_den_Z(lc1_den, la2_den),
           poly_frac_mul_num_Z(lc2_num, la1_num),
           poly_frac_mul_den_Z(lc2_den, la1_den),
           2 * n - 1, 2 * m - 1) &&
        poly_frac_sub_call_frame_Z
          (&(ws->tmp_y_pre), ws->sub_tmp1, ws->sub_tmp2,
           tmp_mul1, tmp_mul2,
           tmp_y_pre_num, tmp_y_pre_den,
           tmp_mul1_num, tmp_mul1_den, tmp_mul2_num, tmp_mul2_den,
           old_tmp_y_pre_num_deg, old_tmp_y_pre_den_deg,
           2 * n - 1, 2 * m - 1,
           poly_frac_mul_num_Z(lc1_num, la2_num),
           poly_frac_mul_den_Z(lc1_den, la2_den),
            poly_frac_mul_num_Z(lc2_num, la1_num),
            poly_frac_mul_den_Z(lc2_den, la1_den)) *
        line_intersection_xpre_rest_frame_Z
          (ws, l1, l2,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_y_pre_num, tmp_y_pre_den, tmp_det_num, tmp_det_den,
           ws->sub_tmp1, ws->sub_tmp2,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           old_tmp_y_pre_num_deg, old_tmp_y_pre_den_deg,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) *
        rat_poly_store_Z
          (tmp_x_pre, tmp_x_pre_num, tmp_x_pre_den,
           2 * n + 2 * m - 3, 4 * m - 3,
           line_x_pre_num_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_x_pre_den_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den)) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_sub(&(ws->tmp_y_pre), ws->sub_tmp1, ws->sub_tmp2,
                tmp_mul1, tmp_mul2);

  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        tmp_mul1 == &(ws->tmp_mul1) &&
        l1_A == &(l1->A) &&
        l2_B == &(l2->B) &&
        tmp_mul1 != 0 && l1_A != 0 && l2_B != 0 &&
        poly_frac_mul_call_ready_Z(la1_num, la1_den, lb2_num, lb2_den, n, m) &&
        line_intersection_ypre_frame_Z
          (ws,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_x_pre_num, tmp_x_pre_den,
           tmp_y_pre_num, tmp_y_pre_den,
           tmp_det_num, tmp_det_den,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           n, m,
           line_x_pre_num_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_x_pre_den_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_y_pre_num_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den),
           line_y_pre_den_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den)) *
        rat_poly_store_undef_Z
          (&(ws->tmp_det), tmp_det_num, tmp_det_den,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           (2 * n - 1) + (2 * m - 1) - 1,
           (2 * m - 1) + (2 * m - 1) - 1) *
        IntArray::undef_full(ws->sub_tmp1, 2 * n + 2 * m - 3) *
        IntArray::undef_full(ws->sub_tmp2, 2 * n + 2 * m - 3) *
        rat_poly_store_undef_Z
          (tmp_mul2, tmp_mul2_num, tmp_mul2_den,
           n + n - 1, m + m - 1,
           n + n - 1, m + m - 1) *
        rat_poly_store_undef_Z
          (tmp_mul1, tmp_mul1_num, tmp_mul1_den,
           n + n - 1, m + m - 1,
           n + n - 1, m + m - 1) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_mul(tmp_mul1, l1_A, l2_B);
  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        tmp_mul2 == &(ws->tmp_mul2) &&
        l2_A == &(l2->A) &&
        l1_B == &(l1->B) &&
        tmp_mul2 != 0 && l2_A != 0 && l1_B != 0 &&
        poly_frac_mul_call_ready_Z(la2_num, la2_den, lb1_num, lb1_den, n, m) &&
        line_intersection_ypre_frame_Z
          (ws,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_x_pre_num, tmp_x_pre_den,
           tmp_y_pre_num, tmp_y_pre_den,
           tmp_det_num, tmp_det_den,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           n, m,
           line_x_pre_num_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_x_pre_den_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_y_pre_num_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den),
           line_y_pre_den_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den)) *
        rat_poly_store_undef_Z
          (&(ws->tmp_det), tmp_det_num, tmp_det_den,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           (2 * n - 1) + (2 * m - 1) - 1,
           (2 * m - 1) + (2 * m - 1) - 1) *
        IntArray::undef_full(ws->sub_tmp1, 2 * n + 2 * m - 3) *
        IntArray::undef_full(ws->sub_tmp2, 2 * n + 2 * m - 3) *
        rat_poly_store_undef_Z
          (tmp_mul2, tmp_mul2_num, tmp_mul2_den,
           n + n - 1, m + m - 1,
           n + n - 1, m + m - 1) *
        rat_poly_store_Z
          (tmp_mul1, tmp_mul1_num, tmp_mul1_den,
           n + n - 1, m + m - 1,
           poly_frac_mul_num_Z(la1_num, lb2_num),
           poly_frac_mul_den_Z(la1_den, lb2_den)) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_mul(tmp_mul2, l2_A, l1_B);
  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        tmp_det == &(ws->tmp_det) &&
        tmp_mul1 == &(ws->tmp_mul1) &&
        tmp_mul2 == &(ws->tmp_mul2) &&
        tmp_det != 0 && tmp_mul1 != 0 && tmp_mul2 != 0 &&
        sub_tmp1 != 0 && sub_tmp2 != 0 &&
        poly_frac_sub_call_ready_Z
          (poly_frac_mul_num_Z(la1_num, lb2_num),
           poly_frac_mul_den_Z(la1_den, lb2_den),
           poly_frac_mul_num_Z(la2_num, lb1_num),
           poly_frac_mul_den_Z(la2_den, lb1_den),
           2 * n - 1, 2 * m - 1) &&
        line_intersection_ypre_frame_Z
          (ws,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_x_pre_num, tmp_x_pre_den,
           tmp_y_pre_num, tmp_y_pre_den,
           tmp_det_num, tmp_det_den,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           n, m,
           line_x_pre_num_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_x_pre_den_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_y_pre_num_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den),
           line_y_pre_den_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den)) *
        poly_frac_sub_call_frame_Z
          (&(ws->tmp_det), ws->sub_tmp1, ws->sub_tmp2,
           tmp_mul1, tmp_mul2,
           tmp_det_num, tmp_det_den,
           tmp_mul1_num, tmp_mul1_den, tmp_mul2_num, tmp_mul2_den,
           old_tmp_det_num_deg, old_tmp_det_den_deg,
           2 * n - 1, 2 * m - 1,
           poly_frac_mul_num_Z(la1_num, lb2_num),
           poly_frac_mul_den_Z(la1_den, lb2_den),
           poly_frac_mul_num_Z(la2_num, lb1_num),
           poly_frac_mul_den_Z(la2_den, lb1_den)) *
        rat_line_store_Z
          (l1, a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           n, m, la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den) *
        rat_line_store_Z
          (l2, a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m, la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_sub(&(ws->tmp_det), ws->sub_tmp1, ws->sub_tmp2,
                tmp_mul1, tmp_mul2);

  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        out_x == &(out->x) &&
        out_x != 0 && tmp_x_pre != 0 && tmp_det != 0 &&
        poly_frac_div_call_ready_Z
          (line_x_pre_num_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_x_pre_den_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_det_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_det_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           2 * n + 2 * m - 3, 4 * m - 3) &&
        line_intersection_xdiv_frame_Z
          (out_x, tmp_x_pre, tmp_det, ws, l1, l2,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_mul1_num, tmp_mul1_den, tmp_mul2_num, tmp_mul2_den,
           tmp_x_pre_num, tmp_x_pre_den,
           tmp_y_pre_num, tmp_y_pre_den,
           tmp_det_num, tmp_det_den,
           ws->sub_tmp1, ws->sub_tmp2,
           old_out_x_num_deg, old_out_x_den_deg,
           old_out_y_num_deg, old_out_y_den_deg,
           a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m,
           line_x_pre_num_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_x_pre_den_Z
             (lb1_num, lb1_den, lc1_num, lc1_den,
              lb2_num, lb2_den, lc2_num, lc2_den),
           line_y_pre_num_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den),
           line_y_pre_den_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den),
           line_det_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_det_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_div(out_x, tmp_x_pre, tmp_det);
  /*@ Assert
        line_intersection_common_ctx_Z
          (ws, ws@pre, l1@pre, l2@pre, out, tmp_mul1, tmp_mul2, tmp_x_pre, tmp_y_pre,
           tmp_det, sub_tmp1, sub_tmp2, out_x, out_y, l1, l2,
           l1_A, l1_B, l1_C, l2_A, l2_B, l2_C,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den) &&
        out_y == &(out->y) &&
        out_y != 0 && tmp_y_pre != 0 && tmp_det != 0 &&
        poly_frac_div_call_ready_Z
          (line_y_pre_num_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den),
           line_y_pre_den_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den),
           line_det_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_det_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           2 * n + 2 * m - 3, 4 * m - 3) &&
        line_intersection_ydiv_frame_Z
          (out_y, tmp_y_pre, tmp_det, ws, l1, l2,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_mul1_num, tmp_mul1_den, tmp_mul2_num, tmp_mul2_den,
           tmp_x_pre_num, tmp_x_pre_den,
           tmp_y_pre_num, tmp_y_pre_den,
           tmp_det_num, tmp_det_den,
           ws->sub_tmp1, ws->sub_tmp2,
           old_out_y_num_deg, old_out_y_den_deg,
           a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m,
           line_y_pre_num_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den),
           line_y_pre_den_Z
             (la1_num, la1_den, lc1_num, lc1_den,
              la2_num, la2_den, lc2_num, lc2_den),
           line_det_num_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_det_den_Z
             (la1_num, la1_den, lb1_num, lb1_den,
              la2_num, la2_den, lb2_num, lb2_den),
           line_intersection_x_num_Z
             (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
              la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
           line_intersection_x_den_Z
             (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
              la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  poly_frac_div(out_y, tmp_y_pre, tmp_det);
  /*@ Assert
        ws == ws@pre && l1 == l1@pre && l2 == l2@pre &&
        line_intersection_result_ok_Z
          (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den,
           line_intersection_x_num_Z
             (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
              la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
           line_intersection_x_den_Z
             (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
              la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
           line_intersection_y_num_Z
             (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
              la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den),
           line_intersection_y_den_Z
             (la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
              la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)) &&
        store(&l2_C, struct rat_poly*, l2_C) *
        store(&l2_B, struct rat_poly*, l2_B) *
        store(&l2_A, struct rat_poly*, l2_A) *
        store(&l1_C, struct rat_poly*, l1_C) *
        store(&l1_B, struct rat_poly*, l1_B) *
        store(&l1_A, struct rat_poly*, l1_A) *
        store(&out_y, struct rat_poly*, out_y) *
        store(&out_x, struct rat_poly*, out_x) *
        store(&tmp_det, struct rat_poly*, tmp_det) *
        store(&tmp_y_pre, struct rat_poly*, tmp_y_pre) *
        store(&tmp_x_pre, struct rat_poly*, tmp_x_pre) *
        store(&tmp_mul2, struct rat_poly*, tmp_mul2) *
        store(&tmp_mul1, struct rat_poly*, tmp_mul1) *
        store(&out, struct rat_point*, out) *
        line_intersection_result_frame_Z
          (ws, l1, l2,
           out_x_num, out_x_den, out_y_num, out_y_den,
           tmp_mul1_num, tmp_mul1_den, tmp_mul2_num, tmp_mul2_den,
           tmp_x_pre_num, tmp_x_pre_den,
           tmp_y_pre_num, tmp_y_pre_den,
           tmp_det_num, tmp_det_den,
           ws->sub_tmp1, ws->sub_tmp2,
           a1_num, a1_den, b1_num, b1_den, c1_num, c1_den,
           a2_num, a2_den, b2_num, b2_den, c2_num, c2_den,
           n, m,
           la1_num, la1_den, lb1_num, lb1_den, lc1_num, lc1_den,
           la2_num, la2_den, lb2_num, lb2_den, lc2_num, lc2_den)
  */
  return;
}
