#include "int_array_def.h"
#include "rat_geo_def.h"
#include "rat_poly_extra_iface.h"
#include "rat_poly_ops.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.ellipse_frame_lib */
/*@ Extern Coq (rat_ellipse_store_Z :
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Assertion)
               (rat_ellipse_param_result_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (rat_ellipse_param_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (rat_ellipse_param_constants_spec_R :
                  list Z -> list Z -> list Z -> list Z -> Prop)
               (rat_poly_two_spec_R : list Z -> list Z -> Prop)
               (rat_ellipse_param_after_t2_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (rat_ellipse_missed_point_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (rat_ellipse_conic_raw_spec_R :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Prop)
               (ellipse_square_num_Z : list Z -> Z -> list Z)
               (ellipse_square_den_Z : list Z -> Z -> list Z)
               (ellipse_square_num_deg_Z : Z -> Z -> Z)
               (ellipse_square_den_deg_Z : Z -> Z -> Z)
               (ellipse_raw_b_base_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_raw_b_base_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_raw_b_base_num_deg_Z : Z -> Z -> Z)
               (ellipse_raw_b_base_den_deg_Z : Z -> Z -> Z)
               (ellipse_dir_xy_num_Z : list Z -> list Z -> Z -> list Z)
               (ellipse_dir_xy_den_Z : list Z -> list Z -> Z -> list Z)
               (ellipse_dir_xy_num_deg_Z : Z -> Z -> Z)
               (ellipse_dir_xy_den_deg_Z : Z -> Z -> Z)
               (ellipse_raw_b_scaled_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_raw_b_scaled_den_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_raw_b_scaled_num_deg_Z : Z -> Z -> Z)
               (ellipse_raw_b_scaled_den_deg_Z : Z -> Z -> Z)
               (ellipse_raw_b_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (ellipse_raw_b_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_raw_b_num_deg_Z : Z -> Z -> Z)
               (ellipse_raw_b_den_deg_Z : Z -> Z -> Z)
               (rat_ellipse_param_call_frame_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_ellipse_param_workspace_undef_Z : Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_after_t2_workspace_Z :
                  Z -> list Z -> list Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_after_addsub_workspace_Z :
                  Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_after_mul_two_t_tail_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_y_tail_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_workspace_result_Z :
                  Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_ellipse_param_result_frame_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_ellipse_missed_point_result_frame_Z :
                  Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_c_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
                (rat_ellipse_conic_raw_c_resources_Z :
                   Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_ready_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_d_resources_Z :
                   Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_seed_resources_Z :
                   Z -> Z -> Z -> Assertion)
                (rat_poly_store_value_exists_Z :
                   Z -> Z -> Z -> list Z -> list Z -> Assertion)
               (rat_poly_store_exists_Z : Z -> Assertion)
               (rat_poly_undef_exists_Z : Z -> Z -> Z -> Assertion)
               (rat_poly_binary_workspace_core_undef_exists_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_poly_binary_workspace_tmp_undef_exists_Z :
                  Z -> Z -> Z -> Z -> Assertion)
               (rat_poly_binary_workspace_core_store_exists_Z : Z -> Assertion)
               (rat_poly_binary_workspace_tmp_store_exists_Z : Z -> Assertion)
               (rat_ellipse_addsub_tmp_len_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_general_num_deg_Z : Z -> Z -> Z)
               (rat_poly_general_den_deg_Z : Z -> Z -> Z)
               (ellipse_missed_real_num_deg_Z : Z -> Z -> Z)
               (ellipse_missed_real_den_deg_Z : Z -> Z -> Z)
               (ellipse_missed_out_num_deg_Z : Z -> Z -> Z)
               (ellipse_missed_out_den_deg_Z : Z -> Z -> Z)
               (rat_poly_add_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
               (rat_poly_sub_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
               (rat_poly_mul_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
               (rat_poly_div_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
               (rat_poly_add_general_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> list Z)
               (rat_poly_add_general_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_sub_general_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> list Z)
               (rat_poly_sub_general_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_mul_general_num_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_mul_general_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_div_general_num_Z :
                  list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (rat_poly_div_general_den_Z :
                  list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (ellipse_t2_num_Z : list Z -> Z -> list Z)
               (ellipse_t2_den_Z : list Z -> Z -> list Z)
               (ellipse_one_plus_t2_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_one_plus_t2_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_one_minus_t2_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_one_minus_t2_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_two_t_num_Z : list Z -> list Z -> Z -> list Z)
               (ellipse_two_t_den_Z : list Z -> list Z -> Z -> list Z)
               (ellipse_alpha_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_alpha_den_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_beta_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_beta_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_real_alpha_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_real_alpha_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_imag_beta_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (ellipse_imag_beta_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_real_coord_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_real_coord_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_imag_coord_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_imag_coord_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (ellipse_x_shift_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_x_shift_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_y_shift_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_y_shift_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_t2_num_deg_Z : Z -> Z -> Z)
               (ellipse_t2_den_deg_Z : Z -> Z -> Z)
               (ellipse_one_plus_t2_num_deg_Z : Z -> Z -> Z)
               (ellipse_one_plus_t2_den_deg_Z : Z -> Z -> Z)
               (ellipse_two_t_num_deg_Z : Z -> Z)
               (ellipse_two_t_den_deg_Z : Z -> Z)
               (ellipse_alpha_num_deg_Z : Z -> Z -> Z)
               (ellipse_alpha_den_deg_Z : Z -> Z -> Z)
               (ellipse_beta_num_deg_Z : Z -> Z -> Z)
               (ellipse_beta_den_deg_Z : Z -> Z -> Z)
               (ellipse_real_alpha_num_deg_Z : Z -> Z -> Z)
               (ellipse_real_alpha_den_deg_Z : Z -> Z -> Z)
               (ellipse_imag_beta_num_deg_Z : Z -> Z -> Z)
               (ellipse_imag_beta_den_deg_Z : Z -> Z -> Z)
               (ellipse_real_coord_num_deg_Z : Z -> Z -> Z)
               (ellipse_real_coord_den_deg_Z : Z -> Z -> Z)
               (ellipse_imag_coord_num_deg_Z : Z -> Z -> Z)
               (ellipse_imag_coord_den_deg_Z : Z -> Z -> Z)
               (ellipse_shift_num_deg_Z : Z -> Z -> Z)
               (ellipse_shift_den_deg_Z : Z -> Z -> Z)
               (ellipse_out_num_deg_Z : Z -> Z -> Z)
               (ellipse_out_den_deg_Z : Z -> Z -> Z)
*/

/*
 * Ellipse model:
 *
 *   U = real_scale * (dir_x, dir_y)
 *   V = imag_scale * (-dir_y, dir_x)
 *   P = center + alpha U + beta V
 *   alpha^2 + beta^2 = 1
 *
 * Rational single-parameter form:
 *
 *   alpha = (1 - t^2) / (1 + t^2)
 *   beta  = 2t / (1 + t^2)
 *
 * This covers all finite rational points except the local point (-1,0),
 * which is returned by rat_ellipse_missed_point.
 */

struct rat_ellipse rat_ellipse_make(struct rat_point center,
                                    struct rat_poly real_scale,
                                    struct rat_poly imag_scale,
                                    struct rat_poly dir_x,
                                    struct rat_poly dir_y)
{
  struct rat_ellipse e;
  e.center = center;
  e.real_scale = real_scale;
  e.imag_scale = imag_scale;
  e.dir_x = dir_x;
  e.dir_y = dir_y;
  return e;
}

void rat_ellipse_param_point_impl(struct rat_ellipse_param_workspace *ws,
                                  struct rat_ellipse *e,
                                  struct rat_poly *t,
                                  struct rat_poly *one,
                                  struct rat_poly *two)
/*@ With n m
         cx_num cx_den cy_num cy_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den
         t_num t_den one_num one_den two_num two_den
    Require ws != 0 && e != 0 && t != 0 && one != 0 && two != 0 &&
            &(e->center) != 0 &&
            &(e->center.x) != 0 && &(e->center.y) != 0 &&
            &(e->real_scale) != 0 && &(e->imag_scale) != 0 &&
            &(e->dir_x) != 0 && &(e->dir_y) != 0 &&
            &(ws->out.x) != 0 && &(ws->out.y) != 0 &&
            &(ws->t2) != 0 && &(ws->one_plus_t2) != 0 &&
            &(ws->one_minus_t2) != 0 && &(ws->two_t) != 0 &&
            &(ws->alpha) != 0 && &(ws->beta) != 0 &&
            &(ws->real_alpha) != 0 && &(ws->imag_beta) != 0 &&
            &(ws->real_x) != 0 && &(ws->imag_x) != 0 &&
            &(ws->real_y) != 0 && &(ws->imag_y) != 0 &&
            &(ws->x_shift) != 0 && &(ws->y_shift) != 0 &&
            &(ws->op_t2) != 0 && &(ws->op_one_plus_t2) != 0 &&
            &(ws->op_one_minus_t2) != 0 && &(ws->op_two_t) != 0 &&
            &(ws->op_alpha) != 0 && &(ws->op_beta) != 0 &&
            &(ws->op_real_alpha) != 0 && &(ws->op_imag_beta) != 0 &&
            &(ws->op_real_x) != 0 && &(ws->op_imag_x) != 0 &&
            &(ws->op_x_shift) != 0 && &(ws->op_out_x) != 0 &&
            &(ws->op_real_y) != 0 && &(ws->op_imag_y) != 0 &&
            &(ws->op_y_shift) != 0 && &(ws->op_out_y) != 0 &&
            rat_ellipse_param_call_ready_Z
              (cx_num, cx_den, cy_num, cy_den,
               one_num, one_den, two_num, two_den, t_num, t_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               n, m) &&
            rat_ellipse_param_constants_spec_R(one_num, one_den, two_num, two_den) &&
            rat_ellipse_param_call_frame_Z
              (ws, e, t, one, two,
               cx_num, cx_den, cy_num, cy_den,
               one_num, one_den, two_num, two_den, t_num, t_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               n, m)
    Ensure rat_ellipse_param_result_frame_Z
             (ws, e, t, one, two,
              cx_num, cx_den, cy_num, cy_den,
              one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den,
              n, m)
*/
{
  rat_poly_square_general(&(ws->op_t2), &(ws->t2), t);
  /*@ Assert
        rat_ellipse_param_after_t2_ready_Z
          (cx_num, cx_den, cy_num, cy_den,
           one_num, one_den, two_num, two_den, t_num, t_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           n, m) &&
        rat_poly_undef_exists_Z
          (&(ws->two_t),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_two_t),
           rat_poly_general_num_deg_Z(n, n),
           rat_poly_general_den_deg_Z(m, m)) *
        rat_ellipse_param_after_t2_workspace_Z(ws, t_num, t_den, n, m) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(t, n, m, t_num, t_den) *
        rat_poly_store_value_exists_Z(one, n, m, one_num, one_den) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den)
  */
  rat_poly_add_general(&(ws->op_one_plus_t2),
                       &(ws->one_plus_t2), one, &(ws->t2));
  rat_poly_sub_general(&(ws->op_one_minus_t2),
                       &(ws->one_minus_t2), one, &(ws->t2));
  /*@ Assert
        rat_ellipse_param_after_t2_ready_Z
          (cx_num, cx_den, cy_num, cy_den,
           one_num, one_den, two_num, two_den, t_num, t_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           n, m) &&
        rat_poly_mul_general_call_ready_Z
          (two_num, two_den, t_num, t_den, n, m, n, m) &&
        rat_poly_div_general_call_ready_Z
          (ellipse_one_minus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_one_minus_t2_den_Z(one_den, t_den, n, m),
           ellipse_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_one_plus_t2_den_Z(one_den, t_den, n, m),
           rat_poly_sub_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) &&
        rat_poly_div_general_call_ready_Z
          (ellipse_two_t_num_Z(two_num, t_num, n),
           ellipse_two_t_den_Z(two_den, t_den, m),
           ellipse_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_one_plus_t2_den_Z(one_den, t_den, n, m),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           rat_poly_add_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) &&
        rat_poly_undef_exists_Z
          (&(ws->two_t),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_two_t),
           rat_poly_general_num_deg_Z(n, n),
           rat_poly_general_den_deg_Z(m, m)) *
        rat_ellipse_param_after_addsub_workspace_Z
          (ws, one_num, one_den, t_num, t_den, n, m) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(t, n, m, t_num, t_den) *
        rat_poly_store_value_exists_Z(one, n, m, one_num, one_den) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den)
  */

  rat_poly_mul_general(&(ws->op_two_t), &(ws->two_t), two, t);
  /*@ Assert
        rat_ellipse_param_after_t2_ready_Z
          (cx_num, cx_den, cy_num, cy_den,
           one_num, one_den, two_num, two_den, t_num, t_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           n, m) &&
        rat_poly_div_general_call_ready_Z
          (ellipse_one_minus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_one_minus_t2_den_Z(one_den, t_den, n, m),
           ellipse_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_one_plus_t2_den_Z(one_den, t_den, n, m),
           rat_poly_sub_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) &&
        rat_poly_div_general_call_ready_Z
          (ellipse_two_t_num_Z(two_num, t_num, n),
           ellipse_two_t_den_Z(two_den, t_den, m),
           ellipse_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_one_plus_t2_den_Z(one_den, t_den, n, m),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           rat_poly_add_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) &&
        rat_poly_store_value_exists_Z
          (&(ws->two_t),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           ellipse_two_t_num_Z(two_num, t_num, n),
           ellipse_two_t_den_Z(two_den, t_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->one_plus_t2),
           rat_poly_add_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           ellipse_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_one_plus_t2_den_Z(one_den, t_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->one_minus_t2),
           rat_poly_sub_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           ellipse_one_minus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_one_minus_t2_den_Z(one_den, t_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->alpha),
           rat_poly_div_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)))) *
        rat_poly_undef_exists_Z
          (&(ws->beta),
           rat_poly_div_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)))) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_alpha),
           rat_poly_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_general_den_deg_Z
             (rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)))) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_beta),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)))) *
        rat_ellipse_param_after_mul_two_t_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(t, n, m, t_num, t_den) *
        rat_poly_store_value_exists_Z(one, n, m, one_num, one_den) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den)
  */
  rat_poly_div_general(&(ws->op_alpha),
                       &(ws->alpha), &(ws->one_minus_t2), &(ws->one_plus_t2));
  rat_poly_div_general(&(ws->op_beta),
                       &(ws->beta), &(ws->two_t), &(ws->one_plus_t2));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (ellipse_alpha_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_alpha_den_Z
             (one_den, t_den, one_num, t_num, n, m),
           real_num, real_den,
           rat_poly_div_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           n, m) &&
        rat_poly_mul_general_call_ready_Z
          (ellipse_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, n, m),
           ellipse_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, n, m),
           imag_num, imag_den,
           rat_poly_div_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           n, m) &&
        rat_poly_store_value_exists_Z
          (&(ws->alpha),
           rat_poly_div_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           ellipse_alpha_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           ellipse_alpha_den_Z
             (one_den, t_den, one_num, t_num, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->beta),
           rat_poly_div_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           ellipse_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, n, m),
           ellipse_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->real_alpha),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_div_general_num_deg_Z
                (rat_poly_sub_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_sub_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              rat_poly_div_general_den_deg_Z
                (rat_poly_sub_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_sub_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_div_general_num_deg_Z
                (rat_poly_sub_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_sub_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              rat_poly_div_general_den_deg_Z
                (rat_poly_sub_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_sub_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->imag_beta),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_div_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                 rat_poly_mul_general_den_deg_Z(n, m, n, m),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              rat_poly_div_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                 rat_poly_mul_general_den_deg_Z(n, m, n, m),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_div_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                 rat_poly_mul_general_den_deg_Z(n, m, n, m),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              rat_poly_div_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                 rat_poly_mul_general_den_deg_Z(n, m, n, m),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_real_alpha),
           rat_poly_general_num_deg_Z
             (rat_poly_div_general_num_deg_Z
                (rat_poly_sub_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_sub_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              n),
           rat_poly_general_den_deg_Z
             (rat_poly_div_general_den_deg_Z
                (rat_poly_sub_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_sub_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_imag_beta),
           rat_poly_general_num_deg_Z
             (rat_poly_div_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                 rat_poly_mul_general_den_deg_Z(n, m, n, m),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              n),
           rat_poly_general_den_deg_Z
             (rat_poly_div_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                 rat_poly_mul_general_den_deg_Z(n, m, n, m),
                 rat_poly_add_general_num_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m)),
                 rat_poly_add_general_den_deg_Z
                   (n, m, rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m))),
              m)) *
        rat_ellipse_param_after_mul_two_t_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den)
  */

  rat_poly_mul_general(&(ws->op_real_alpha),
                       &(ws->real_alpha), &(ws->alpha), &(e->real_scale));
  rat_poly_mul_general(&(ws->op_imag_beta),
                       &(ws->imag_beta), &(ws->beta), &(e->imag_scale));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (ellipse_real_alpha_num_Z
             (one_num, one_den, t_num, t_den, real_num, n, m),
           ellipse_real_alpha_den_Z
             (one_den, t_den, one_num, t_num, real_den, n, m),
           dir_x_num, dir_x_den,
           ellipse_real_alpha_num_deg_Z(n, m),
           ellipse_real_alpha_den_deg_Z(n, m),
           n, m) &&
        rat_poly_mul_general_call_ready_Z
          (ellipse_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           ellipse_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m),
           dir_y_num, dir_y_den,
           ellipse_imag_beta_num_deg_Z(n, m),
           ellipse_imag_beta_den_deg_Z(n, m),
           n, m) &&
        rat_poly_store_value_exists_Z
          (&(ws->real_alpha),
           ellipse_real_alpha_num_deg_Z(n, m),
           ellipse_real_alpha_den_deg_Z(n, m),
           ellipse_real_alpha_num_Z
             (one_num, one_den, t_num, t_den, real_num, n, m),
           ellipse_real_alpha_den_Z
             (one_den, t_den, one_num, t_num, real_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_beta),
           ellipse_imag_beta_num_deg_Z(n, m),
           ellipse_imag_beta_den_deg_Z(n, m),
           ellipse_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           ellipse_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->real_x),
           rat_poly_mul_general_num_deg_Z
             (ellipse_real_alpha_num_deg_Z(n, m),
              ellipse_real_alpha_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (ellipse_real_alpha_num_deg_Z(n, m),
              ellipse_real_alpha_den_deg_Z(n, m),
              n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->imag_x),
           rat_poly_mul_general_num_deg_Z
             (ellipse_imag_beta_num_deg_Z(n, m),
              ellipse_imag_beta_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (ellipse_imag_beta_num_deg_Z(n, m),
              ellipse_imag_beta_den_deg_Z(n, m),
              n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_real_x),
           rat_poly_general_num_deg_Z
             (ellipse_real_alpha_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (ellipse_real_alpha_den_deg_Z(n, m), m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_imag_x),
           rat_poly_general_num_deg_Z
             (ellipse_imag_beta_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (ellipse_imag_beta_den_deg_Z(n, m), m)) *
        rat_ellipse_param_after_mul_two_t_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den)
  */

  rat_poly_mul_general(&(ws->op_real_x),
                       &(ws->real_x), &(ws->real_alpha), &(e->dir_x));
  rat_poly_mul_general(&(ws->op_imag_x),
                       &(ws->imag_x), &(ws->imag_beta), &(e->dir_y));
  /*@ Assert
        rat_poly_sub_general_call_ready_Z
          (ellipse_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_x_num, n, m),
           ellipse_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_x_den, n, m),
           ellipse_imag_coord_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, dir_y_num, n, m),
           ellipse_imag_coord_den_Z
             (two_den, t_den, one_num, one_den,
              t_num, imag_den, dir_y_den, n, m),
           ellipse_real_coord_num_deg_Z(n, m),
           ellipse_real_coord_den_deg_Z(n, m),
           ellipse_imag_coord_num_deg_Z(n, m),
           ellipse_imag_coord_den_deg_Z(n, m)) &&
        rat_poly_add_general_call_ready_Z
          (cx_num, cx_den,
           ellipse_x_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_x_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m),
           n, m, ellipse_shift_num_deg_Z(n, m),
           ellipse_shift_den_deg_Z(n, m)) &&
        rat_poly_store_value_exists_Z
          (&(ws->real_x),
           ellipse_real_coord_num_deg_Z(n, m),
           ellipse_real_coord_den_deg_Z(n, m),
           ellipse_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_x_num, n, m),
           ellipse_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_x_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_x),
           ellipse_imag_coord_num_deg_Z(n, m),
           ellipse_imag_coord_den_deg_Z(n, m),
           ellipse_imag_coord_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, dir_y_num, n, m),
           ellipse_imag_coord_den_Z
             (two_den, t_den, one_num, one_den,
              t_num, imag_den, dir_y_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->x_shift),
           rat_poly_sub_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_x_shift),
           rat_poly_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m)),
           rat_poly_sub_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->out.x),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_x),
           rat_poly_general_num_deg_Z
             (n, ellipse_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_ellipse_param_y_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den)
  */
  rat_poly_sub_general(&(ws->op_x_shift),
                       &(ws->x_shift), &(ws->real_x), &(ws->imag_x));
  /*@ Assert
        rat_poly_add_general_call_ready_Z
          (cx_num, cx_den,
           ellipse_x_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_x_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m),
           n, m, ellipse_shift_num_deg_Z(n, m),
           ellipse_shift_den_deg_Z(n, m)) &&
        rat_ellipse_param_y_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z
          (&(ws->x_shift),
           ellipse_shift_num_deg_Z(n, m),
           ellipse_shift_den_deg_Z(n, m),
           ellipse_x_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_x_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->out.x),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_x),
           rat_poly_general_num_deg_Z
             (n, ellipse_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den)
  */
  rat_poly_add_general(&(ws->op_out_x),
                       &(ws->out.x), &(e->center.x), &(ws->x_shift));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (ellipse_real_alpha_num_Z
             (one_num, one_den, t_num, t_den, real_num, n, m),
           ellipse_real_alpha_den_Z
             (one_den, t_den, one_num, t_num, real_den, n, m),
           dir_y_num, dir_y_den,
           ellipse_real_alpha_num_deg_Z(n, m),
           ellipse_real_alpha_den_deg_Z(n, m),
           n, m) &&
        rat_poly_mul_general_call_ready_Z
          (ellipse_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           ellipse_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m),
           dir_x_num, dir_x_den,
           ellipse_imag_beta_num_deg_Z(n, m),
           ellipse_imag_beta_den_deg_Z(n, m),
           n, m) &&
        rat_poly_undef_exists_Z
          (&(ws->out.y),
           ellipse_out_num_deg_Z(n, m),
           ellipse_out_den_deg_Z(n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->real_y),
           rat_poly_mul_general_num_deg_Z
             (ellipse_real_alpha_num_deg_Z(n, m),
              ellipse_real_alpha_den_deg_Z(n, m), n, m),
           rat_poly_mul_general_den_deg_Z
             (ellipse_real_alpha_num_deg_Z(n, m),
              ellipse_real_alpha_den_deg_Z(n, m), n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->imag_y),
           rat_poly_mul_general_num_deg_Z
             (ellipse_imag_beta_num_deg_Z(n, m),
              ellipse_imag_beta_den_deg_Z(n, m), n, m),
           rat_poly_mul_general_den_deg_Z
             (ellipse_imag_beta_num_deg_Z(n, m),
              ellipse_imag_beta_den_deg_Z(n, m), n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->y_shift),
           ellipse_shift_num_deg_Z(n, m),
           ellipse_shift_den_deg_Z(n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_real_y),
           rat_poly_general_num_deg_Z
             (ellipse_real_alpha_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (ellipse_real_alpha_den_deg_Z(n, m), m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_imag_y),
           rat_poly_general_num_deg_Z
             (ellipse_imag_beta_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (ellipse_imag_beta_den_deg_Z(n, m), m)) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_y_shift),
           rat_poly_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_y),
           rat_poly_general_num_deg_Z
             (n, ellipse_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->real_alpha),
           ellipse_real_alpha_num_deg_Z(n, m),
           ellipse_real_alpha_den_deg_Z(n, m),
           ellipse_real_alpha_num_Z
             (one_num, one_den, t_num, t_den, real_num, n, m),
           ellipse_real_alpha_den_Z
             (one_den, t_den, one_num, t_num, real_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_beta),
           ellipse_imag_beta_num_deg_Z(n, m),
           ellipse_imag_beta_den_deg_Z(n, m),
           ellipse_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           ellipse_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m)) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den)
  */

  rat_poly_mul_general(&(ws->op_real_y),
                       &(ws->real_y), &(ws->real_alpha), &(e->dir_y));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (ellipse_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           ellipse_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m),
           dir_x_num, dir_x_den,
           ellipse_imag_beta_num_deg_Z(n, m),
           ellipse_imag_beta_den_deg_Z(n, m),
           n, m) &&
        rat_poly_store_value_exists_Z
          (&(ws->real_y),
           ellipse_real_coord_num_deg_Z(n, m),
           ellipse_real_coord_den_deg_Z(n, m),
           ellipse_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_y_num, n, m),
           ellipse_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_y_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_beta),
           ellipse_imag_beta_num_deg_Z(n, m),
           ellipse_imag_beta_den_deg_Z(n, m),
           ellipse_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           ellipse_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->imag_y),
           rat_poly_mul_general_num_deg_Z
             (ellipse_imag_beta_num_deg_Z(n, m),
              ellipse_imag_beta_den_deg_Z(n, m), n, m),
           rat_poly_mul_general_den_deg_Z
             (ellipse_imag_beta_num_deg_Z(n, m),
              ellipse_imag_beta_den_deg_Z(n, m), n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->y_shift),
           ellipse_shift_num_deg_Z(n, m),
           ellipse_shift_den_deg_Z(n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_imag_y),
           rat_poly_general_num_deg_Z
             (ellipse_imag_beta_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (ellipse_imag_beta_den_deg_Z(n, m), m)) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_y_shift),
           rat_poly_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->out.y),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_y),
           rat_poly_general_num_deg_Z
             (n, ellipse_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den)
  */
  rat_poly_mul_general(&(ws->op_imag_y),
                       &(ws->imag_y), &(ws->imag_beta), &(e->dir_x));
  /*@ Assert
        rat_poly_add_general_call_ready_Z
          (ellipse_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_y_num, n, m),
           ellipse_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_y_den, n, m),
           ellipse_imag_coord_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, dir_x_num, n, m),
           ellipse_imag_coord_den_Z
             (two_den, t_den, one_num, one_den,
              t_num, imag_den, dir_x_den, n, m),
           ellipse_real_coord_num_deg_Z(n, m),
           ellipse_real_coord_den_deg_Z(n, m),
           ellipse_imag_coord_num_deg_Z(n, m),
           ellipse_imag_coord_den_deg_Z(n, m)) &&
        rat_poly_add_general_call_ready_Z
          (cy_num, cy_den,
           ellipse_y_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_y_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m),
           n, m, ellipse_shift_num_deg_Z(n, m),
           ellipse_shift_den_deg_Z(n, m)) &&
        rat_poly_store_value_exists_Z
          (&(ws->real_y),
           ellipse_real_coord_num_deg_Z(n, m),
           ellipse_real_coord_den_deg_Z(n, m),
           ellipse_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_y_num, n, m),
           ellipse_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_y_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_y),
           ellipse_imag_coord_num_deg_Z(n, m),
           ellipse_imag_coord_den_deg_Z(n, m),
           ellipse_imag_coord_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, dir_x_num, n, m),
           ellipse_imag_coord_den_Z
             (two_den, t_den, one_num, one_den,
              t_num, imag_den, dir_x_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->y_shift),
           rat_poly_add_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_y_shift),
           rat_poly_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (ellipse_real_coord_num_deg_Z(n, m),
              ellipse_real_coord_den_deg_Z(n, m),
              ellipse_imag_coord_num_deg_Z(n, m),
              ellipse_imag_coord_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->out.y),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_y),
           rat_poly_general_num_deg_Z
             (n, ellipse_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den)
  */
  rat_poly_add_general(&(ws->op_y_shift),
                       &(ws->y_shift), &(ws->real_y), &(ws->imag_y));
  /*@ Assert
        rat_poly_add_general_call_ready_Z
          (cy_num, cy_den,
           ellipse_y_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_y_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m),
           n, m, ellipse_shift_num_deg_Z(n, m),
           ellipse_shift_den_deg_Z(n, m)) &&
        rat_poly_store_value_exists_Z
          (&(ws->y_shift),
           ellipse_shift_num_deg_Z(n, m),
           ellipse_shift_den_deg_Z(n, m),
           ellipse_y_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_y_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->out.y),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_y),
           rat_poly_general_num_deg_Z
             (n, ellipse_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, ellipse_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, ellipse_shift_num_deg_Z(n, m),
              ellipse_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den)
  */
  rat_poly_add_general(&(ws->op_out_y),
                       &(ws->out.y), &(e->center.y), &(ws->y_shift));
  /*@ Assert
        rat_ellipse_param_result_frame_Z
          (ws, e, t, one, two,
           cx_num, cx_den, cy_num, cy_den,
           one_num, one_den, two_num, two_den, t_num, t_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           n, m)
  */

  return;
}

void rat_ellipse_missed_point(struct rat_center_conic_missed_point_workspace *ws,
                              struct rat_ellipse *e,
                              struct rat_poly *zero)
/*@ With n m
         cx_num cx_den cy_num cy_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den
         zero_num zero_den
    Require ws != 0 && e != 0 && zero != 0 &&
            &(e->center.x) != 0 && &(e->center.y) != 0 &&
            &(e->real_scale) != 0 && &(e->dir_x) != 0 && &(e->dir_y) != 0 &&
            &(ws->out.x) != 0 && &(ws->out.y) != 0 &&
            &(ws->real_x) != 0 && &(ws->real_y) != 0 &&
            &(ws->op_real_x) != 0 && &(ws->op_real_y) != 0 &&
            &(ws->op_out_x) != 0 && &(ws->op_out_y) != 0 &&
            rat_ellipse_missed_point_call_ready_Z
              (cx_num, cx_den, cy_num, cy_den,
               real_num, real_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               n, m) &&
            rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
            rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
            rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
            rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
            rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
            rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
            rat_poly_store_value_exists_Z(zero, n, m, zero_num, zero_den) *
            rat_poly_undef_exists_Z
              (&(ws->real_x),
               rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
            rat_poly_undef_exists_Z
              (&(ws->real_y),
               rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
            rat_poly_undef_exists_Z
              (&(ws->out.x),
               rat_poly_sub_general_num_deg_Z
                 (n, m,
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m,
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
            rat_poly_undef_exists_Z
              (&(ws->out.y),
               rat_poly_sub_general_num_deg_Z
                 (n, m,
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m,
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_real_x),
               rat_poly_general_num_deg_Z(n, n),
               rat_poly_general_den_deg_Z(m, m)) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_real_y),
               rat_poly_general_num_deg_Z(n, n),
               rat_poly_general_den_deg_Z(m, m)) *
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (&(ws->op_out_x),
               rat_poly_general_num_deg_Z
                 (n, rat_poly_mul_general_num_deg_Z(n, m, n, m)),
               rat_poly_general_den_deg_Z
                 (m, rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_sub_general_num_deg_Z
                 (n, m,
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (&(ws->op_out_y),
               rat_poly_general_num_deg_Z
                 (n, rat_poly_mul_general_num_deg_Z(n, m, n, m)),
               rat_poly_general_den_deg_Z
                 (m, rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_sub_general_num_deg_Z
                 (n, m,
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)))
    Ensure rat_ellipse_missed_point_result_frame_Z
              (ws, e, zero,
               cx_num, cx_den, cy_num, cy_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               zero_num, zero_den, n, m)
*/
{
  rat_poly_mul_general(&(ws->op_real_x),
                       &(ws->real_x), &(e->real_scale), &(e->dir_x));
  rat_poly_mul_general(&(ws->op_real_y),
                       &(ws->real_y), &(e->real_scale), &(e->dir_y));
  rat_poly_sub_general(&(ws->op_out_x),
                       &(ws->out.x), &(e->center.x), &(ws->real_x));
  rat_poly_sub_general(&(ws->op_out_y),
                       &(ws->out.y), &(e->center.y), &(ws->real_y));
  return;
}

struct rat_conic rat_ellipse_conic_raw(struct rat_ellipse_conic_workspace *ws,
                                       struct rat_ellipse *e,
                                       struct rat_poly *zero,
                                       struct rat_poly *two)
/*@ With n m
         cx_num cx_den cy_num cy_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den
         raw_A_num_deg raw_A_den_deg raw_B_num_deg raw_B_den_deg
         raw_C_num_deg raw_C_den_deg raw_D_num_deg raw_D_den_deg
         raw_E_num_deg raw_E_den_deg raw_F_num_deg raw_F_den_deg
         raw_A_num raw_A_den raw_B_num raw_B_den
         raw_C_num raw_C_den raw_D_num raw_D_den
         raw_E_num raw_E_den raw_F_num raw_F_den
         two_num two_den
         sub_tmp1 sub_tmp2
    Require ws != 0 && e != 0 && two != 0 &&
            &(ws->raw.A) != 0 && &(ws->raw.B) != 0 && &(ws->raw.C) != 0 &&
            &(ws->raw.D) != 0 && &(ws->raw.E) != 0 && &(ws->raw.F) != 0 &&
            &(ws->real2) != 0 && &(ws->imag2) != 0 &&
            &(ws->dir_x2) != 0 && &(ws->dir_y2) != 0 &&
            &(ws->dir_xy) != 0 && &(ws->dir_norm) != 0 &&
            &(ws->dir_norm2) != 0 &&
            &(ws->tmp1) != 0 && &(ws->tmp2) != 0 &&
            &(ws->tmp3) != 0 && &(ws->tmp4) != 0 &&
            &(ws->raw_c_left) != 0 && &(ws->raw_c_right) != 0 &&
            &(ws->raw_d_left_seed) != 0 &&
            &(ws->raw_d_left_core) != 0 &&
            &(ws->raw_d_left) != 0 &&
            &(ws->raw_d_right_seed) != 0 &&
            &(ws->raw_d_right_core) != 0 &&
            &(ws->raw_d_right) != 0 &&
            &(ws->op_d_left_seed) != 0 &&
            &(ws->op_d_left_core) != 0 &&
            &(ws->op_d_left_two) != 0 &&
            &(ws->op_d_right_seed) != 0 &&
            &(ws->op_d_right_core) != 0 &&
            &(ws->op_d_right_two) != 0 &&
            &(ws->op_raw_d) != 0 &&
            &(e->center.x) != 0 && &(e->center.y) != 0 &&
            &(e->real_scale) != 0 && &(e->imag_scale) != 0 &&
            &(e->dir_x) != 0 && &(e->dir_y) != 0 &&
            rat_poly_two_spec_R(two_num, two_den) &&
            rat_poly_square_general_call_ready_Z(real_num, real_den, n, m) &&
            rat_poly_square_general_call_ready_Z(imag_num, imag_den, n, m) &&
            rat_poly_square_general_call_ready_Z(dir_x_num, dir_x_den, n, m) &&
            rat_poly_square_general_call_ready_Z(dir_y_num, dir_y_den, n, m) &&
            rat_poly_mul_general_call_ready_Z
              (dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m, n, m) &&
            rat_poly_add_general_call_ready_Z
              (rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
               rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
               rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
               rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m)) &&
            rat_poly_square_general_call_ready_Z
              (rat_poly_add_general_num_Z
                 (rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
                  rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
                  rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
                  rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_den_Z
                 (rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
                  rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) &&
            rat_poly_mul_general_call_ready_Z
              (dir_x_num, dir_x_den, cx_num, cx_den, n, m, n, m) &&
            rat_poly_mul_general_call_ready_Z
              (dir_y_num, dir_y_den, cy_num, cy_den, n, m, n, m) &&
            rat_poly_add_general_call_ready_Z
              (rat_poly_mul_general_num_Z(dir_x_num, cx_num, n, n),
               rat_poly_mul_general_den_Z(dir_x_den, cx_den, m, m),
               rat_poly_mul_general_num_Z(dir_y_num, cy_num, n, n),
               rat_poly_mul_general_den_Z(dir_y_den, cy_den, m, m),
               rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m),
               rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m)) &&
            rat_poly_neg_call_ready_Z
              (rat_poly_add_general_num_Z
                 (rat_poly_mul_general_num_Z(dir_x_num, cx_num, n, n),
                  rat_poly_mul_general_den_Z(dir_x_den, cx_den, m, m),
                  rat_poly_mul_general_num_Z(dir_y_num, cy_num, n, n),
                  rat_poly_mul_general_den_Z(dir_y_den, cy_den, m, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_add_general_den_Z
                 (rat_poly_mul_general_den_Z(dir_x_den, cx_den, m, m),
                  rat_poly_mul_general_den_Z(dir_y_den, cy_den, m, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_add_general_den_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m))) &&
            rat_poly_mul_general_call_ready_Z
              (dir_y_num, dir_y_den, cx_num, cx_den, n, m, n, m) &&
            rat_poly_mul_general_call_ready_Z
              (dir_x_num, dir_x_den, cy_num, cy_den, n, m, n, m) &&
            rat_poly_sub_general_call_ready_Z
              (rat_poly_mul_general_num_Z(dir_y_num, cx_num, n, n),
               rat_poly_mul_general_den_Z(dir_y_den, cx_den, m, m),
               rat_poly_mul_general_num_Z(dir_x_num, cy_num, n, n),
               rat_poly_mul_general_den_Z(dir_x_den, cy_den, m, m),
               rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m),
               rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m)) &&
            rat_poly_mul_general_call_ready_Z
              (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
               rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
               rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
               rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m)) &&
            rat_poly_mul_general_call_ready_Z
              (rat_poly_mul_general_num_Z(real_num, real_num, n, n),
               rat_poly_mul_general_den_Z(real_den, real_den, m, m),
               rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
               rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m)) &&
            rat_poly_add_general_call_ready_Z
              (rat_poly_mul_general_num_Z
                 (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
                  rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_mul_general_den_Z
                 (rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
                  rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_num_Z
                 (rat_poly_mul_general_num_Z(real_num, real_num, n, n),
                  rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_mul_general_den_Z
                 (rat_poly_mul_general_den_Z(real_den, real_den, m, m),
                  rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
                rat_poly_mul_general_den_deg_Z
                  (rat_poly_square_general_num_deg_Z(n, m),
                   rat_poly_square_general_den_deg_Z(n, m),
                   rat_poly_square_general_num_deg_Z(n, m),
                   rat_poly_square_general_den_deg_Z(n, m))) &&
            rat_poly_mul_general_call_ready_Z
              (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
               rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
               rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
               rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m)) &&
            rat_poly_mul_general_call_ready_Z
              (rat_poly_mul_general_num_Z(real_num, real_num, n, n),
               rat_poly_mul_general_den_Z(real_den, real_den, m, m),
               rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
               rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m)) &&
            rat_poly_add_general_call_ready_Z
              (rat_poly_mul_general_num_Z
                 (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
                  rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_mul_general_den_Z
                 (rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
                  rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_num_Z
                 (rat_poly_mul_general_num_Z(real_num, real_num, n, n),
                  rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_mul_general_den_Z
                 (rat_poly_mul_general_den_Z(real_den, real_den, m, m),
                  rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) &&
            rat_poly_sub_general_call_ready_Z
              (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
               rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
               rat_poly_mul_general_num_Z(real_num, real_num, n, n),
               rat_poly_mul_general_den_Z(real_den, real_den, m, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m),
               rat_poly_square_general_num_deg_Z(n, m),
               rat_poly_square_general_den_deg_Z(n, m)) &&
            rat_poly_mul_general_call_ready_Z
              (ellipse_raw_b_base_num_Z(imag_num, imag_den, real_num, real_den, n, m),
               ellipse_raw_b_base_den_Z(imag_den, real_den, n, m),
               ellipse_dir_xy_num_Z(dir_x_num, dir_y_num, n),
               ellipse_dir_xy_den_Z(dir_x_den, dir_y_den, m),
               ellipse_raw_b_base_num_deg_Z(n, m),
               ellipse_raw_b_base_den_deg_Z(n, m),
               ellipse_dir_xy_num_deg_Z(n, m),
               ellipse_dir_xy_den_deg_Z(n, m)) &&
            rat_poly_mul_general_call_ready_Z
              (ellipse_raw_b_scaled_num_Z
                 (imag_num, imag_den, real_num, real_den, dir_x_num, dir_y_num, n, m),
               ellipse_raw_b_scaled_den_Z
                 (imag_den, real_den, dir_x_den, dir_y_den, n, m),
               two_num, two_den,
               ellipse_raw_b_scaled_num_deg_Z(n, m),
               ellipse_raw_b_scaled_den_deg_Z(n, m),
               n, m) &&
            rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
            rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
            rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
            rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
            rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
            rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
            rat_poly_store_value_exists_Z(two, n, m, two_num, two_den) *
            rat_poly_binary_workspace_core_undef_exists_Z(&(ws->op_square_real), n, m) *
            rat_poly_binary_workspace_core_undef_exists_Z(&(ws->op_square_imag), n, m) *
            rat_poly_binary_workspace_core_undef_exists_Z(&(ws->op_square_dir_x), n, m) *
            rat_poly_binary_workspace_core_undef_exists_Z(&(ws->op_square_dir_y), n, m) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_dir_xy),
               rat_poly_general_num_deg_Z(n, n),
               rat_poly_general_den_deg_Z(m, m)) *
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (&(ws->op_add_dir_norm),
               rat_poly_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_general_den_deg_Z
                 (rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_square_dir_norm),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_center_dot_x),
               rat_poly_general_num_deg_Z(n, n),
               rat_poly_general_den_deg_Z(m, m)) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_center_dot_y),
               rat_poly_general_num_deg_Z(n, n),
               rat_poly_general_den_deg_Z(m, m)) *
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (&(ws->op_add_center_dot),
               rat_poly_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m)),
               rat_poly_general_den_deg_Z
                 (rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_center_cross_x),
               rat_poly_general_num_deg_Z(n, n),
               rat_poly_general_den_deg_Z(m, m)) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_center_cross_y),
               rat_poly_general_num_deg_Z(n, n),
               rat_poly_general_den_deg_Z(m, m)) *
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (&(ws->op_sub_center_cross),
               rat_poly_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m)),
               rat_poly_general_den_deg_Z
                 (rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_sub_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_raw_a1),
               rat_poly_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_general_den_deg_Z
                 (rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_raw_a2),
               rat_poly_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_general_den_deg_Z
                 (rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (&(ws->op_add_raw_a),
               rat_poly_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_general_den_deg_Z
                 (rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                   rat_poly_square_general_den_deg_Z(n, m),
                   rat_poly_square_general_num_deg_Z(n, m),
                   rat_poly_square_general_den_deg_Z(n, m)))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_raw_c1),
               rat_poly_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_general_den_deg_Z
                 (rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_raw_c2),
               rat_poly_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_general_den_deg_Z
                 (rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (&(ws->op_add_raw_c),
               rat_poly_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_general_den_deg_Z
                 (rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)))) *
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (&(ws->op_sub_raw_b_base),
               rat_poly_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m)),
               rat_poly_general_den_deg_Z
                 (rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_raw_b_base),
               rat_poly_general_num_deg_Z
                 (ellipse_raw_b_base_num_deg_Z(n, m),
                  ellipse_dir_xy_num_deg_Z(n, m)),
               rat_poly_general_den_deg_Z
                 (ellipse_raw_b_base_den_deg_Z(n, m),
                  ellipse_dir_xy_den_deg_Z(n, m))) *
            rat_poly_binary_workspace_core_undef_exists_Z
              (&(ws->op_mul_raw_b_two),
               rat_poly_general_num_deg_Z(ellipse_raw_b_scaled_num_deg_Z(n, m), n),
               rat_poly_general_den_deg_Z(ellipse_raw_b_scaled_den_deg_Z(n, m), m)) *
            rat_poly_undef_exists_Z(&(ws->real2), rat_poly_square_general_num_deg_Z(n, m), rat_poly_square_general_den_deg_Z(n, m)) *
            rat_poly_undef_exists_Z(&(ws->imag2), rat_poly_square_general_num_deg_Z(n, m), rat_poly_square_general_den_deg_Z(n, m)) *
            rat_poly_undef_exists_Z(&(ws->dir_x2), rat_poly_square_general_num_deg_Z(n, m), rat_poly_square_general_den_deg_Z(n, m)) *
            rat_poly_undef_exists_Z(&(ws->dir_y2), rat_poly_square_general_num_deg_Z(n, m), rat_poly_square_general_den_deg_Z(n, m)) *
            rat_poly_undef_exists_Z(&(ws->dir_xy), rat_poly_mul_general_num_deg_Z(n, m, n, m), rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
            rat_poly_undef_exists_Z
              (&(ws->dir_norm),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_undef_exists_Z
              (&(ws->dir_norm2),
               rat_poly_square_general_num_deg_Z
                 (rat_poly_add_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_add_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_square_general_den_deg_Z
                 (rat_poly_add_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_add_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)))) *
            rat_poly_undef_exists_Z(&(ws->center_dot_x), rat_poly_mul_general_num_deg_Z(n, m, n, m), rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
            rat_poly_undef_exists_Z(&(ws->center_dot_y), rat_poly_mul_general_num_deg_Z(n, m, n, m), rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
            rat_poly_undef_exists_Z
              (&(ws->center_dot),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_add_general_den_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
            rat_poly_undef_exists_Z
              (&(ws->neg_center_dot),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_add_general_den_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
            rat_poly_undef_exists_Z(&(ws->center_cross_x), rat_poly_mul_general_num_deg_Z(n, m, n, m), rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
            rat_poly_undef_exists_Z(&(ws->center_cross_y), rat_poly_mul_general_num_deg_Z(n, m, n, m), rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
            rat_poly_undef_exists_Z
              (&(ws->center_cross),
               rat_poly_sub_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m)),
               rat_poly_sub_general_den_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
            rat_poly_undef_exists_Z
              (&(ws->tmp1),
               rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_undef_exists_Z
              (&(ws->tmp2),
               rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_undef_exists_Z
              (&(ws->raw_c_left),
               rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_undef_exists_Z
              (&(ws->raw_c_right),
               rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_undef_exists_Z
              (&(ws->tmp3),
               rat_poly_sub_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))) *
            rat_poly_undef_exists_Z
              (&(ws->tmp4),
               rat_poly_mul_general_num_deg_Z
                 (ellipse_raw_b_base_num_deg_Z(n, m),
                  ellipse_raw_b_base_den_deg_Z(n, m),
                  ellipse_dir_xy_num_deg_Z(n, m),
                  ellipse_dir_xy_den_deg_Z(n, m)),
               rat_poly_mul_general_den_deg_Z
                 (ellipse_raw_b_base_num_deg_Z(n, m),
                  ellipse_raw_b_base_den_deg_Z(n, m),
                  ellipse_dir_xy_num_deg_Z(n, m),
                  ellipse_dir_xy_den_deg_Z(n, m))) *
            store(&(ws->sub_tmp1), int*, sub_tmp1) *
            store(&(ws->sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full(sub_tmp1, 2 * n + 2 * m - 3) *
            IntArray::undef_full(sub_tmp2, 2 * n + 2 * m - 3) *
            rat_poly_undef_exists_Z
              (&(ws->raw.A),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_add_general_den_deg_Z
                 (rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)))) *
            rat_poly_undef_exists_Z
              (&(ws->raw.B), ellipse_raw_b_num_deg_Z(n, m), ellipse_raw_b_den_deg_Z(n, m)) *
            rat_poly_undef_exists_Z
              (&(ws->raw.C),
               rat_poly_add_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_add_general_den_deg_Z
                 (rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_num_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_mul_general_den_deg_Z
                    (rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m),
                     rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)))) *
            rat_ellipse_conic_raw_d_resources_Z
              (ws, cx_num, cx_den, cy_num, cy_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               two_num, two_den, n, m) *
            rat_poly_undef_exists_Z(&(ws->raw.E), n, m) *
            rat_poly_undef_exists_Z(&(ws->raw.F), n, m)
    Ensure rat_ellipse_conic_raw_spec_R
             (cx_num, cx_den, cy_num, cy_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den,
              raw_A_num, raw_A_den, raw_B_num, raw_B_den,
              raw_C_num, raw_C_den, raw_D_num, raw_D_den,
              raw_E_num, raw_E_den, raw_F_num, raw_F_den) &&
           rat_poly_store_value_exists_Z
             (&(ws->raw.A), raw_A_num_deg, raw_A_den_deg, raw_A_num, raw_A_den) *
           rat_poly_store_value_exists_Z
             (&(ws->raw.B), raw_B_num_deg, raw_B_den_deg, raw_B_num, raw_B_den) *
           rat_poly_store_value_exists_Z
             (&(ws->raw.C), raw_C_num_deg, raw_C_den_deg, raw_C_num, raw_C_den) *
           rat_poly_store_value_exists_Z
             (&(ws->raw.D), raw_D_num_deg, raw_D_den_deg, raw_D_num, raw_D_den) *
           rat_poly_store_value_exists_Z
             (&(ws->raw.E), raw_E_num_deg, raw_E_den_deg, raw_E_num, raw_E_den) *
           rat_poly_store_value_exists_Z
             (&(ws->raw.F), raw_F_num_deg, raw_F_den_deg, raw_F_num, raw_F_den) *
           rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
           rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
           rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
           rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
           rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
           rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
           rat_poly_store_value_exists_Z(two, n, m, two_num, two_den)
*/
{
  /*
   * Let q=(x-cx,y-cy), r=real_scale, s=imag_scale,
   * dx=dir_x, dy=dir_y.
   *
   * L1 = dx*(x-cx) + dy*(y-cy)
   * L2 = dx*(y-cy) - dy*(x-cx)
   *
   * The raw equation is:
   *   s^2*L1^2 + r^2*L2^2 - r^2*s^2*(dx^2+dy^2)^2 = 0.
   */
  rat_poly_square_general(&(ws->op_square_real),
                          &(ws->real2), &(e->real_scale));
  rat_poly_square_general(&(ws->op_square_imag),
                          &(ws->imag2), &(e->imag_scale));
  rat_poly_square_general(&(ws->op_square_dir_x),
                          &(ws->dir_x2), &(e->dir_x));
  rat_poly_square_general(&(ws->op_square_dir_y),
                          &(ws->dir_y2), &(e->dir_y));
  rat_poly_mul_general(&(ws->op_mul_dir_xy),
                       &(ws->dir_xy), &(e->dir_x), &(e->dir_y));
  rat_poly_add_general(&(ws->op_add_dir_norm),
                       &(ws->dir_norm), &(ws->dir_x2), &(ws->dir_y2));
  rat_poly_square_general(&(ws->op_square_dir_norm),
                          &(ws->dir_norm2), &(ws->dir_norm));

  rat_poly_mul_general(&(ws->op_mul_center_dot_x),
                       &(ws->center_dot_x), &(e->dir_x), &(e->center.x));
  rat_poly_mul_general(&(ws->op_mul_center_dot_y),
                       &(ws->center_dot_y), &(e->dir_y), &(e->center.y));
  rat_poly_add_general(&(ws->op_add_center_dot),
                       &(ws->center_dot), &(ws->center_dot_x), &(ws->center_dot_y));
  rat_poly_neg(&(ws->neg_center_dot), &(ws->center_dot));

  rat_poly_mul_general(&(ws->op_mul_center_cross_x),
                       &(ws->center_cross_x), &(e->dir_y), &(e->center.x));
  rat_poly_mul_general(&(ws->op_mul_center_cross_y),
                       &(ws->center_cross_y), &(e->dir_x), &(e->center.y));
  rat_poly_sub_general(&(ws->op_sub_center_cross),
                       &(ws->center_cross), &(ws->center_cross_x), &(ws->center_cross_y));

  rat_poly_mul_general(&(ws->op_mul_raw_a1),
                       &(ws->tmp1), &(ws->imag2), &(ws->dir_x2));
  rat_poly_mul_general(&(ws->op_mul_raw_a2),
                       &(ws->tmp2), &(ws->real2), &(ws->dir_y2));
  rat_poly_add_general(&(ws->op_add_raw_a),
                       &(ws->raw.A), &(ws->tmp1), &(ws->tmp2));

  rat_poly_sub_general(&(ws->op_sub_raw_b_base),
                       &(ws->tmp3), &(ws->imag2), &(ws->real2));
  /*@ Assert
        ws != 0 && e != 0 && two != 0 &&
        &(e->center.x) != 0 && &(e->center.y) != 0 &&
        &(e->real_scale) != 0 && &(e->imag_scale) != 0 &&
        &(e->dir_x) != 0 && &(e->dir_y) != 0 &&
        &(ws->op_mul_raw_b_base) != 0 &&
        &(ws->op_mul_raw_b_two) != 0 &&
        &(ws->tmp4) != 0 && &(ws->raw.B) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (ellipse_raw_b_base_num_Z(imag_num, imag_den, real_num, real_den, n, m),
           ellipse_raw_b_base_den_Z(imag_den, real_den, n, m),
           ellipse_dir_xy_num_Z(dir_x_num, dir_y_num, n),
           ellipse_dir_xy_den_Z(dir_x_den, dir_y_den, m),
           ellipse_raw_b_base_num_deg_Z(n, m),
           ellipse_raw_b_base_den_deg_Z(n, m),
           ellipse_dir_xy_num_deg_Z(n, m),
           ellipse_dir_xy_den_deg_Z(n, m)) &&
        rat_poly_mul_general_call_ready_Z
          (ellipse_raw_b_scaled_num_Z
             (imag_num, imag_den, real_num, real_den, dir_x_num, dir_y_num, n, m),
           ellipse_raw_b_scaled_den_Z
             (imag_den, real_den, dir_x_den, dir_y_den, n, m),
           two_num, two_den,
           rat_poly_mul_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m)),
            rat_poly_mul_general_den_deg_Z
              (rat_poly_sub_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m)),
            n, m) &&
        rat_ellipse_conic_raw_c_ready_Z
          (real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m) &&
        rat_ellipse_conic_raw_d_ready_Z
          (cx_num, cx_den, cy_num, cy_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           two_num, two_den, n, m) &&
        rat_poly_store_value_exists_Z
          (&(ws->tmp3),
           rat_poly_sub_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           ellipse_raw_b_base_num_Z(imag_num, imag_den, real_num, real_den, n, m),
           ellipse_raw_b_base_den_Z(imag_den, real_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_xy),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           ellipse_dir_xy_num_Z(dir_x_num, dir_y_num, n),
           ellipse_dir_xy_den_Z(dir_x_den, dir_y_den, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_b_base),
           rat_poly_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z(n, m, n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_sub_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->tmp4),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m))) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_b_two),
           rat_poly_general_num_deg_Z(ellipse_raw_b_scaled_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z(ellipse_raw_b_scaled_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw.B),
           rat_poly_mul_general_num_deg_Z
             (ellipse_raw_b_scaled_num_deg_Z(n, m),
              ellipse_raw_b_scaled_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
              (ellipse_raw_b_scaled_num_deg_Z(n, m),
               ellipse_raw_b_scaled_den_deg_Z(n, m),
               n, m)) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den) *
        rat_ellipse_conic_raw_c_resources_Z
          (ws, real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m) *
        rat_ellipse_conic_raw_d_resources_Z
          (ws, cx_num, cx_den, cy_num, cy_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           two_num, two_den, n, m)
  */
  rat_poly_mul_general(&(ws->op_mul_raw_b_base),
                       &(ws->tmp4), &(ws->tmp3), &(ws->dir_xy));
  /*@ Assert
        ws != 0 && e != 0 && two != 0 &&
        &(e->center.x) != 0 && &(e->center.y) != 0 &&
        &(e->real_scale) != 0 && &(e->imag_scale) != 0 &&
        &(e->dir_x) != 0 && &(e->dir_y) != 0 &&
        &(ws->op_mul_raw_b_two) != 0 &&
        &(ws->raw.B) != 0 &&
        &(ws->raw.D) != 0 &&
        &(ws->imag2) != 0 && &(ws->real2) != 0 &&
        &(ws->neg_center_dot) != 0 &&
        &(ws->center_cross) != 0 &&
        &(ws->raw_d_left_seed) != 0 &&
        &(ws->raw_d_left_core) != 0 &&
        &(ws->raw_d_left) != 0 &&
        &(ws->raw_d_right_seed) != 0 &&
        &(ws->raw_d_right_core) != 0 &&
        &(ws->raw_d_right) != 0 &&
        &(ws->op_d_left_seed) != 0 &&
        &(ws->op_d_left_core) != 0 &&
        &(ws->op_d_left_two) != 0 &&
        &(ws->op_d_right_seed) != 0 &&
        &(ws->op_d_right_core) != 0 &&
        &(ws->op_d_right_two) != 0 &&
        &(ws->op_raw_d) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (ellipse_raw_b_scaled_num_Z
             (imag_num, imag_den, real_num, real_den, dir_x_num, dir_y_num, n, m),
           ellipse_raw_b_scaled_den_Z
             (imag_den, real_den, dir_x_den, dir_y_den, n, m),
           two_num, two_den,
            ellipse_raw_b_scaled_num_deg_Z(n, m),
            ellipse_raw_b_scaled_den_deg_Z(n, m),
            n, m) &&
        rat_ellipse_conic_raw_c_ready_Z
          (real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m) &&
        rat_ellipse_conic_raw_d_ready_Z
          (cx_num, cx_den, cy_num, cy_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           two_num, two_den, n, m) &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
           rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
           dir_x_num, dir_x_den,
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_left_seed),
           rat_poly_general_num_deg_Z(rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z(rat_poly_square_general_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_left_seed),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
           rat_poly_mul_general_den_Z(imag_den, imag_den, m, m)) *
        rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z
          (&(ws->real2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(real_num, real_num, n, n),
           rat_poly_mul_general_den_Z(real_den, real_den, m, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->neg_center_dot),
           ellipse_center_dot_num_deg_Z(n, m),
           ellipse_center_dot_den_deg_Z(n, m),
           ellipse_neg_center_dot_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_neg_center_dot_den_Z(cx_den, cy_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->center_cross),
           ellipse_center_cross_num_deg_Z(n, m),
           ellipse_center_cross_den_deg_Z(n, m),
           ellipse_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_center_cross_den_Z(cx_den, cy_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_left_core),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_left_core),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_num_deg_Z(n, m),
              ellipse_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_num_deg_Z(n, m),
              ellipse_center_dot_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_left_two),
           rat_poly_general_num_deg_Z(ellipse_raw_d_core_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z(ellipse_raw_d_core_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_left),
           rat_poly_mul_general_num_deg_Z
             (ellipse_raw_d_core_num_deg_Z(n, m),
              ellipse_raw_d_core_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (ellipse_raw_d_core_num_deg_Z(n, m),
              ellipse_raw_d_core_den_deg_Z(n, m),
              n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_right_seed),
           rat_poly_general_num_deg_Z(rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z(rat_poly_square_general_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_right_seed),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_right_core),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_right_core),
           ellipse_raw_d_core_num_deg_Z(n, m),
           ellipse_raw_d_core_den_deg_Z(n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_right_two),
           rat_poly_general_num_deg_Z(ellipse_raw_d_core_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z(ellipse_raw_d_core_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_right),
           ellipse_raw_d_term_num_deg_Z(n, m),
           ellipse_raw_d_term_den_deg_Z(n, m)) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_raw_d),
           rat_poly_general_num_deg_Z
             (ellipse_raw_d_term_num_deg_Z(n, m),
              ellipse_raw_d_term_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (ellipse_raw_d_term_den_deg_Z(n, m),
              ellipse_raw_d_term_den_deg_Z(n, m)),
           ellipse_raw_d_num_deg_Z(n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw.D),
           ellipse_raw_d_num_deg_Z(n, m),
           ellipse_raw_d_den_deg_Z(n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->tmp4),
           ellipse_raw_b_scaled_num_deg_Z(n, m),
           ellipse_raw_b_scaled_den_deg_Z(n, m),
           ellipse_raw_b_scaled_num_Z
             (imag_num, imag_den, real_num, real_den, dir_x_num, dir_y_num, n, m),
           ellipse_raw_b_scaled_den_Z
             (imag_den, real_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_b_two),
           rat_poly_general_num_deg_Z(ellipse_raw_b_scaled_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z(ellipse_raw_b_scaled_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw.B),
           rat_poly_mul_general_num_deg_Z
             (ellipse_raw_b_scaled_num_deg_Z(n, m),
              ellipse_raw_b_scaled_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
              (ellipse_raw_b_scaled_num_deg_Z(n, m),
               ellipse_raw_b_scaled_den_deg_Z(n, m),
               n, m)) *
        rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den)
  */
  rat_poly_mul_general(&(ws->op_d_left_seed),
                       &(ws->raw_d_left_seed), &(ws->imag2), &(e->dir_x));
  /*@ Assert
        ws != 0 && e != 0 && two != 0 &&
        &(ws->op_d_left_core) != 0 &&
        &(ws->raw_d_left_core) != 0 &&
        &(ws->raw_d_left_seed) != 0 &&
        &(ws->neg_center_dot) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
              dir_x_num,
              rat_poly_square_general_num_deg_Z(n, m),
              n),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
              dir_x_den,
              rat_poly_square_general_den_deg_Z(n, m),
              m),
           ellipse_neg_center_dot_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_neg_center_dot_den_Z(cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           ellipse_center_dot_num_deg_Z(n, m),
           ellipse_center_dot_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_left_core),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_left_core),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_num_deg_Z(n, m),
              ellipse_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_num_deg_Z(n, m),
              ellipse_center_dot_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->raw_d_left_seed),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
              dir_x_num,
              rat_poly_square_general_num_deg_Z(n, m),
              n),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
              dir_x_den,
              rat_poly_square_general_den_deg_Z(n, m),
              m)) *
        rat_poly_store_value_exists_Z
          (&(ws->neg_center_dot),
           ellipse_center_dot_num_deg_Z(n, m),
           ellipse_center_dot_den_deg_Z(n, m),
           ellipse_neg_center_dot_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_neg_center_dot_den_Z(cx_den, cy_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_left_two),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              n),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_left),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              n, m)) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den)
  */
  rat_poly_mul_general(&(ws->op_d_left_core),
                       &(ws->raw_d_left_core), &(ws->raw_d_left_seed),
                       &(ws->neg_center_dot));
  /*@ Assert
        ws != 0 && e != 0 && two != 0 &&
        &(ws->op_d_left_two) != 0 &&
        &(ws->raw_d_left) != 0 &&
        &(ws->raw_d_left_core) != 0 &&
        &(ws->op_d_right_seed) != 0 &&
        &(ws->raw_d_right_seed) != 0 &&
        &(ws->op_d_right_core) != 0 &&
        &(ws->raw_d_right_core) != 0 &&
        &(ws->center_cross) != 0 &&
        &(ws->real2) != 0 && &(e->dir_y) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z
                (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
                 dir_x_num,
                 rat_poly_square_general_num_deg_Z(n, m),
                 n),
              ellipse_neg_center_dot_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z
                (rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
                 dir_x_den,
                 rat_poly_square_general_den_deg_Z(n, m),
                 m),
              ellipse_neg_center_dot_den_Z(cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_den_deg_Z(n, m)),
           two_num, two_den,
            rat_poly_mul_general_num_deg_Z
              (rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  n, m),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  n, m),
               ellipse_center_dot_num_deg_Z(n, m),
               ellipse_center_dot_den_deg_Z(n, m)),
            rat_poly_mul_general_den_deg_Z
              (rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  n, m),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  n, m),
               ellipse_center_dot_num_deg_Z(n, m),
               ellipse_center_dot_den_deg_Z(n, m)),
            n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_left_two),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              n),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_left),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 ellipse_center_dot_num_deg_Z(n, m),
                 ellipse_center_dot_den_deg_Z(n, m)),
              n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->raw_d_left_core),
            rat_poly_mul_general_num_deg_Z
              (rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  n, m),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  n, m),
               ellipse_center_dot_num_deg_Z(n, m),
               ellipse_center_dot_den_deg_Z(n, m)),
            rat_poly_mul_general_den_deg_Z
              (rat_poly_mul_general_num_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  n, m),
               rat_poly_mul_general_den_deg_Z
                 (rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m),
                  n, m),
               ellipse_center_dot_num_deg_Z(n, m),
               ellipse_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z
                (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
                 dir_x_num,
                 rat_poly_square_general_num_deg_Z(n, m),
                 n),
              ellipse_neg_center_dot_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z
                (rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
                 dir_x_den,
                 rat_poly_square_general_den_deg_Z(n, m),
                 m),
              ellipse_neg_center_dot_den_Z(cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_dot_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_right_seed),
           rat_poly_general_num_deg_Z(rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z(rat_poly_square_general_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_right_seed),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->real2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(real_num, real_num, n, n),
           rat_poly_mul_general_den_Z(real_den, real_den, m, m)) *
        rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_right_core),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_right_core),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_num_deg_Z(n, m),
              ellipse_center_cross_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_num_deg_Z(n, m),
              ellipse_center_cross_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->center_cross),
           ellipse_center_cross_num_deg_Z(n, m),
           ellipse_center_cross_den_deg_Z(n, m),
           ellipse_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_center_cross_den_Z(cx_den, cy_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_mul_general(&(ws->op_d_left_two),
                       &(ws->raw_d_left), &(ws->raw_d_left_core), two);
  rat_poly_mul_general(&(ws->op_d_right_seed),
                       &(ws->raw_d_right_seed), &(ws->real2), &(e->dir_y));
  /*@ Assert
        ws != 0 &&
        &(ws->op_d_right_core) != 0 &&
        &(ws->raw_d_right_core) != 0 &&
        &(ws->raw_d_right_seed) != 0 &&
        &(ws->center_cross) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z(real_num, real_num, n, n),
              dir_y_num,
              rat_poly_square_general_num_deg_Z(n, m),
              n),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z(real_den, real_den, m, m),
              dir_y_den,
              rat_poly_square_general_den_deg_Z(n, m),
              m),
           ellipse_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_center_cross_den_Z(cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           ellipse_center_cross_num_deg_Z(n, m),
           ellipse_center_cross_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_right_core),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_right_core),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_num_deg_Z(n, m),
              ellipse_center_cross_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              ellipse_center_cross_num_deg_Z(n, m),
              ellipse_center_cross_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->raw_d_right_seed),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z(real_num, real_num, n, n),
              dir_y_num,
              rat_poly_square_general_num_deg_Z(n, m),
              n),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z(real_den, real_den, m, m),
              dir_y_den,
              rat_poly_square_general_den_deg_Z(n, m),
              m)) *
        rat_poly_store_value_exists_Z
          (&(ws->center_cross),
           ellipse_center_cross_num_deg_Z(n, m),
           ellipse_center_cross_den_deg_Z(n, m),
           ellipse_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           ellipse_center_cross_den_Z(cx_den, cy_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_mul_general(&(ws->op_d_right_core),
                       &(ws->raw_d_right_core), &(ws->raw_d_right_seed),
                       &(ws->center_cross));
  rat_poly_mul_general(&(ws->op_d_right_two),
                       &(ws->raw_d_right), &(ws->raw_d_right_core), two);
  rat_poly_sub_general(&(ws->op_raw_d),
                       &(ws->raw.D), &(ws->raw_d_left), &(ws->raw_d_right));

  rat_poly_mul_general(&(ws->op_mul_raw_b_two),
                       &(ws->raw.B), &(ws->tmp4), two);

  /*
        ws != 0 &&
        &(ws->op_mul_raw_a1) != 0 &&
        &(ws->op_mul_raw_a2) != 0 &&
        &(ws->op_add_raw_a) != 0 &&
        &(ws->tmp1) != 0 && &(ws->tmp2) != 0 &&
        &(ws->raw.C) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
           rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
           rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m)) &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z(real_num, real_num, n, n),
           rat_poly_mul_general_den_Z(real_den, real_den, m, m),
           rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m)) &&
        rat_poly_add_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
              rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z(imag_den, imag_den, m, m),
              rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z(real_num, real_num, n, n),
              rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z(real_den, real_den, m, m),
              rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) &&
        rat_poly_store_value_exists_Z
          (&(ws->imag2), rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(imag_num, imag_num, n, n),
           rat_poly_mul_general_den_Z(imag_den, imag_den, m, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->real2), rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(real_num, real_num, n, n),
           rat_poly_mul_general_den_Z(real_den, real_den, m, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_y2), rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_x2), rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_a1),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_a2),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_add_raw_a),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_add_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)))) *
        rat_poly_undef_exists_Z
          (&(ws->tmp1),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->tmp2),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw.C),
           rat_poly_add_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_add_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))))
  */
  rat_poly_mul_general(&(ws->op_mul_raw_c1),
                       &(ws->raw_c_left), &(ws->imag2), &(ws->dir_y2));
  rat_poly_mul_general(&(ws->op_mul_raw_c2),
                       &(ws->raw_c_right), &(ws->real2), &(ws->dir_x2));
  rat_poly_add_general(&(ws->op_add_raw_c),
                       &(ws->raw.C), &(ws->raw_c_left), &(ws->raw_c_right));

  rat_poly_mul_general(&(ws->op_scaled_dir),
                       &(ws->tmp1), &(ws->imag2), &(e->dir_y));
  rat_poly_mul_general(&(ws->op_linear_center),
                       &(ws->tmp2), &(ws->tmp1), &(ws->neg_center_dot));
  poly_frac_add(&(ws->tmp3), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp2), &(ws->tmp2));
  rat_poly_mul_general(&(ws->op_scaled_dir),
                       &(ws->tmp4), &(ws->real2), &(e->dir_x));
  rat_poly_mul_general(&(ws->op_linear_center),
                       &(ws->tmp5), &(ws->tmp4), &(ws->center_cross));
  poly_frac_add(&(ws->tmp6), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp5), &(ws->tmp5));
  poly_frac_add(&(ws->raw.E), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp3), &(ws->tmp6));

  poly_frac_mul(&(ws->neg_center_dot2),
                &(ws->neg_center_dot), &(ws->neg_center_dot));
  poly_frac_mul(&(ws->center_cross2),
                &(ws->center_cross), &(ws->center_cross));
  rat_poly_mul_general(&(ws->op_square_center),
                       &(ws->tmp1), &(ws->imag2), &(ws->neg_center_dot2));
  rat_poly_mul_general(&(ws->op_square_center),
                       &(ws->tmp2), &(ws->real2), &(ws->center_cross2));
  poly_frac_add(&(ws->tmp3), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->tmp1), &(ws->tmp2));
  poly_frac_mul(&(ws->tmp4), &(ws->real2), &(ws->imag2));
  rat_poly_mul_general(&(ws->op_norm_tail),
                       &(ws->tmp5), &(ws->tmp4), &(ws->dir_norm2));
  rat_poly_sub_general(&(ws->op_raw_f),
                       &(ws->raw.F), &(ws->tmp3), &(ws->tmp5));

  return ws->raw;
}

struct rat_conic rat_ellipse_conic_coeffs(struct rat_ellipse_conic_workspace *ws,
                                          struct rat_ellipse *e,
                                          struct rat_poly *zero,
                                          struct rat_poly *two)
/*@ With n m
         cx_num cx_den cy_num cy_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den
         zero_num zero_den two_num two_den
    Require ws != 0 && e != 0 && zero != 0 && two != 0 &&
            &(ws->normalize_ws.out.A) != 0 &&
            &(ws->normalize_ws.out.B) != 0 &&
            &(ws->normalize_ws.out.C) != 0 &&
            &(ws->normalize_ws.out.D) != 0 &&
            &(ws->normalize_ws.out.E) != 0 &&
            &(ws->normalize_ws.out.F) != 0 &&
            &(e->center.x) != 0 && &(e->center.y) != 0 &&
            &(e->real_scale) != 0 && &(e->imag_scale) != 0 &&
            &(e->dir_x) != 0 && &(e->dir_y) != 0 &&
            rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
            rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
            rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
            rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
            rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
            rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
            rat_poly_store_value_exists_Z(zero, n, m, zero_num, zero_den) *
            rat_poly_store_value_exists_Z(two, n, m, two_num, two_den) *
            rat_poly_undef_exists_Z(&(ws->normalize_ws.out.A), n, m) *
            rat_poly_undef_exists_Z(&(ws->normalize_ws.out.B), n, m) *
            rat_poly_undef_exists_Z(&(ws->normalize_ws.out.C), n, m) *
            rat_poly_undef_exists_Z(&(ws->normalize_ws.out.D), n, m) *
            rat_poly_undef_exists_Z(&(ws->normalize_ws.out.E), n, m) *
            rat_poly_undef_exists_Z(&(ws->normalize_ws.out.F), n, m)
    Ensure rat_poly_store_exists_Z(&(ws->normalize_ws.out.A)) *
           rat_poly_store_exists_Z(&(ws->normalize_ws.out.B)) *
           rat_poly_store_exists_Z(&(ws->normalize_ws.out.C)) *
           rat_poly_store_exists_Z(&(ws->normalize_ws.out.D)) *
           rat_poly_store_exists_Z(&(ws->normalize_ws.out.E)) *
           rat_poly_store_exists_Z(&(ws->normalize_ws.out.F)) *
           rat_poly_store_value_exists_Z(&(e->center.x), n, m, cx_num, cx_den) *
           rat_poly_store_value_exists_Z(&(e->center.y), n, m, cy_num, cy_den) *
           rat_poly_store_value_exists_Z(&(e->real_scale), n, m, real_num, real_den) *
           rat_poly_store_value_exists_Z(&(e->imag_scale), n, m, imag_num, imag_den) *
           rat_poly_store_value_exists_Z(&(e->dir_x), n, m, dir_x_num, dir_x_den) *
           rat_poly_store_value_exists_Z(&(e->dir_y), n, m, dir_y_num, dir_y_den) *
           rat_poly_store_value_exists_Z(zero, n, m, zero_num, zero_den) *
           rat_poly_store_value_exists_Z(two, n, m, two_num, two_den)
*/
{
  rat_ellipse_conic_raw(ws, e, zero, two);
  return rat_conic_normalize(&(ws->normalize_ws), &(ws->raw));
}

