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
/*@ With (ev : rat_ellipse_val) (onev : rat_frac_val)
         (twov : rat_frac_val) (tv : rat_frac_val) (n m : Z)
    Require ws != 0 && e != 0 && t != 0 && one != 0 && two != 0 &&
            rat_ellipse_param_call_ready_val_Z(ev, onev, twov, tv, n, m) &&
            rat_ellipse_param_constants_spec_val_R(onev, twov) &&
            rat_ellipse_param_call_frame_val_Z(ws, e, t, one, two,
                                               ev, onev, twov, tv, n, m)
    Ensure rat_ellipse_param_point_spec_val_R
             (rat_ellipse_param_point_val(ev, onev, twov, tv, n, m),
              ev, onev, twov, tv, n, m) &&
           rat_ellipse_param_result_frame_val_Z(ws, e, t, one, two,
                                                ev, onev, twov, tv, n, m)
*/
{
  rat_poly_square_general(&(ws->op_t2), &(ws->t2), t);
  /*@ Assert
        rat_ellipse_param_after_t2_ready_val_Z(ev, onev, twov, tv, n, m) &&
        rat_ellipse_param_after_t2_frame_val_Z(ws, e, t, one, two,
                                               ev, onev, twov, tv, n, m)
  */
  rat_poly_add_general(&(ws->op_one_plus_t2),
                       &(ws->one_plus_t2), one, &(ws->t2));
  rat_poly_sub_general(&(ws->op_one_minus_t2),
                       &(ws->one_minus_t2), one, &(ws->t2));
  /*@ Assert
        rat_ellipse_param_after_t2_ready_val_Z(ev, onev, twov, tv, n, m) &&
        rat_ellipse_param_after_addsub_frame_val_Z(ws, e, t, one, two,
                                                   ev, onev, twov, tv, n, m)
  */
  rat_poly_mul_general(&(ws->op_two_t), &(ws->two_t), two, t);
  rat_poly_div_general(&(ws->op_alpha),
                       &(ws->alpha), &(ws->one_minus_t2), &(ws->one_plus_t2));
  rat_poly_div_general(&(ws->op_beta),
                       &(ws->beta), &(ws->two_t), &(ws->one_plus_t2));
  /*@ Assert
        rat_ellipse_param_after_t2_ready_val_Z(ev, onev, twov, tv, n, m) &&
        rat_ellipse_param_after_div_frame_val_Z(ws, e, t, one, two,
                                                ev, onev, twov, tv, n, m)
  */
  rat_poly_mul_general(&(ws->op_real_alpha),
                       &(ws->real_alpha), &(ws->alpha), &(e->real_scale));
  rat_poly_mul_general(&(ws->op_imag_beta),
                       &(ws->imag_beta), &(ws->beta), &(e->imag_scale));
  /*@ Assert
        rat_ellipse_param_after_t2_ready_val_Z(ev, onev, twov, tv, n, m) &&
        rat_ellipse_param_after_realimag_frame_val_Z(ws, e, t, one, two,
                                                     ev, onev, twov, tv, n, m)
  */
  rat_poly_mul_general(&(ws->op_real_x),
                       &(ws->real_x), &(ws->real_alpha), &(e->dir_x));
  rat_poly_mul_general(&(ws->op_imag_x),
                       &(ws->imag_x), &(ws->imag_beta), &(e->dir_y));
  /*@ Assert
        rat_ellipse_param_after_t2_ready_val_Z(ev, onev, twov, tv, n, m) &&
        rat_ellipse_param_after_xmul_frame_val_Z(ws, e, t, one, two,
                                                 ev, onev, twov, tv, n, m)
  */
  rat_poly_sub_general(&(ws->op_x_shift),
                       &(ws->x_shift), &(ws->real_x), &(ws->imag_x));
  /*@ Assert
        rat_ellipse_param_after_t2_ready_val_Z(ev, onev, twov, tv, n, m) &&
        rat_ellipse_param_after_xshift_frame_val_Z(ws, e, t, one, two,
                                                   ev, onev, twov, tv, n, m)
  */
  rat_poly_add_general(&(ws->op_out_x),
                       &(ws->out.x), &(e->center.x), &(ws->x_shift));
  /*@ Assert
        rat_ellipse_param_after_t2_ready_val_Z(ev, onev, twov, tv, n, m) &&
        rat_ellipse_param_after_outx_frame_val_Z(ws, e, t, one, two,
                                                 ev, onev, twov, tv, n, m)
  */
  rat_poly_mul_general(&(ws->op_real_y),
                       &(ws->real_y), &(ws->real_alpha), &(e->dir_y));
  rat_poly_mul_general(&(ws->op_imag_y),
                       &(ws->imag_y), &(ws->imag_beta), &(e->dir_x));
  rat_poly_add_general(&(ws->op_y_shift),
                       &(ws->y_shift), &(ws->real_y), &(ws->imag_y));
  rat_poly_add_general(&(ws->op_out_y),
                       &(ws->out.y), &(e->center.y), &(ws->y_shift));
  return;
}

void rat_ellipse_missed_point(struct rat_center_conic_missed_point_workspace *ws,
                              struct rat_ellipse *e,
                              struct rat_poly *zero)
/*@ With (ev : rat_ellipse_val) (zerov : rat_frac_val) (n m : Z)
    Require ws != 0 && e != 0 && zero != 0 &&
            rat_ellipse_missed_point_call_ready_val_Z(ev, n, m) &&
            rat_ellipse_missed_point_call_frame_val_Z(ws, e, zero,
                                                      ev, zerov, n, m)
    Ensure rat_ellipse_missed_point_spec_val_R
             (rat_ellipse_missed_point_val(ev, n, m), ev) &&
           rat_ellipse_missed_point_result_frame_val_Z(ws, e, zero,
                                                       ev, zerov, n, m)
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

void rat_ellipse_conic_raw(struct rat_ellipse_conic_workspace *ws,
                           struct rat_ellipse *e,
                           struct rat_poly *zero,
                           struct rat_poly *two)
/*@ With (ev : rat_ellipse_val) (twov : rat_frac_val) (n m : Z)
    Require ws != 0 && e != 0 && zero != 0 && two != 0 &&
            rat_ellipse_conic_raw_initial_ready_val_Z(ev, twov, n, m) &&
            rat_ellipse_conic_raw_input_store_val_Z(e, two, ev, twov, n, m) &&
            rat_ellipse_conic_raw_square_workspace_val_Z(ws, n, m) &&
            rat_ellipse_conic_raw_dirxy_workspace_val_Z(ws, n, m) &&
            rat_ellipse_conic_raw_dir_norm_add_workspace_val_Z(ws, n, m) &&
            rat_ellipse_conic_raw_dir_norm_square_workspace_val_Z(ws, n, m) &&
            rat_ellipse_conic_raw_center_dot_workspace_val_Z(ws, n, m) &&
            rat_ellipse_conic_raw_center_cross_workspace_val_Z(ws, n, m)
    Ensure rat_ellipse_conic_raw_spec_val_R(
             ev, rat_ellipse_conic_raw_val_Z(ev, twov, n, m)) &&
           rat_ellipse_conic_raw_result_frame_val_Z(ws, ev, twov, n, m)
*/
{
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

  /*@ Assert rat_ellipse_conic_raw_a_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_center_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_mul_general(&(ws->op_mul_raw_a1),
                       &(ws->tmp1), &(ws->imag2), &(ws->dir_x2));
  rat_poly_mul_general(&(ws->op_mul_raw_a2),
                       &(ws->tmp2), &(ws->real2), &(ws->dir_y2));
  rat_poly_add_general(&(ws->op_add_raw_a),
                       &(ws->raw.A), &(ws->tmp1), &(ws->tmp2));

  /*@ Assert rat_ellipse_conic_raw_b_sub_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_a_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_sub_general(&(ws->op_sub_raw_b_base),
                       &(ws->tmp3), &(ws->imag2), &(ws->real2));

  /*@ Assert rat_ellipse_conic_raw_b_mul_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_b_sub_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_mul_general(&(ws->op_mul_raw_b_base),
                       &(ws->tmp4), &(ws->tmp3), &(ws->dir_xy));

  /*@ Assert rat_ellipse_conic_raw_b_two_ready_val_Z(ev, twov, n, m) &&
              rat_ellipse_conic_raw_after_b_mul_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_mul_general(&(ws->op_mul_raw_b_two),
                       &(ws->raw.B), &(ws->tmp4), two);

  /*@ Assert rat_ellipse_conic_raw_d_left_seed_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_b_two_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */

  rat_poly_mul_general(&(ws->op_d_left_seed),
                       &(ws->raw_d_left_seed), &(ws->imag2), &(e->dir_x));
  /*@ Assert rat_ellipse_conic_raw_d_left_core_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_d_left_seed_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_mul_general(&(ws->op_d_left_core),
                       &(ws->raw_d_left_core), &(ws->raw_d_left_seed),
                       &(ws->neg_center_dot));
  /*@ Assert rat_ellipse_conic_raw_d_right_seed_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_d_left_core_for_right_seed_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_mul_general(&(ws->op_d_right_seed),
                       &(ws->raw_d_right_seed), &(ws->real2), &(e->dir_y));
  /*@ Assert rat_ellipse_conic_raw_d_right_core_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_d_right_seed_for_core_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_mul_general(&(ws->op_d_right_core),
                       &(ws->raw_d_right_core), &(ws->raw_d_right_seed),
                       &(ws->center_cross));
  /*@ Assert rat_ellipse_conic_raw_d_core_sub_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_d_right_core_for_core_sub_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_sub_general(&(ws->op_d_right_two),
                       &(ws->raw_d_left), &(ws->raw_d_left_core),
                       &(ws->raw_d_right_core));
  /*@ Assert rat_ellipse_conic_raw_d_two_ready_val_Z(ev, twov, n, m) &&
              rat_ellipse_conic_raw_after_d_core_sub_frame_val_Z(
                ws, e, two, ev, twov, n, m) &&
              rat_ellipse_conic_raw_d_two_workspace_val_Z(ws, n, m)
  */
  rat_poly_mul_general(&(ws->op_raw_d),
                       &(ws->raw.D), &(ws->raw_d_left), two);
  /*@ Assert rat_ellipse_conic_raw_c_ready_Z(
                rfv_num(rev_real_scale(ev)), rfv_den(rev_real_scale(ev)),
                rfv_num(rev_imag_scale(ev)), rfv_den(rev_imag_scale(ev)),
                rfv_num(rev_dir_x(ev)), rfv_den(rev_dir_x(ev)),
                rfv_num(rev_dir_y(ev)), rfv_den(rev_dir_y(ev)),
                n, m) &&
              rat_ellipse_conic_raw_after_d_done_frame_val_Z(
                ws, e, two, ev, twov, n, m) &&
              rat_ellipse_conic_raw_c_workspace_val_Z(ws, n, m)
  */

  rat_poly_mul_general(&(ws->op_mul_raw_c1),
                       &(ws->raw_c_left), &(ws->imag2), &(ws->dir_y2));
  rat_poly_mul_general(&(ws->op_mul_raw_c2),
                       &(ws->raw_c_right), &(ws->real2), &(ws->dir_x2));
  rat_poly_add_general(&(ws->op_add_raw_c),
                       &(ws->raw.C), &(ws->raw_c_left), &(ws->raw_c_right));
  /*@ Assert rat_ellipse_conic_raw_e_left_seed_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_c_done_frame_val_Z(
                ws, e, two, ev, twov, n, m) &&
              rat_ellipse_conic_raw_e_left_seed_workspace_val_Z(ws, ev, n, m)
  */

  rat_poly_mul_general(&(ws->op_e_left_seed),
                       &(ws->raw_e_left_seed), &(ws->imag2), &(e->dir_y));
  /*@ Assert rat_ellipse_conic_raw_e_left_core_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_e_left_seed_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_mul_general(&(ws->op_e_left_core),
                       &(ws->raw_e_left_core), &(ws->raw_e_left_seed),
                       &(ws->neg_center_dot));
  /*@ Assert rat_ellipse_conic_raw_e_right_seed_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_e_left_core_for_right_seed_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_mul_general(&(ws->op_e_right_seed),
                       &(ws->raw_e_right_seed), &(ws->real2), &(e->dir_x));
  /*@ Assert rat_ellipse_conic_raw_e_right_core_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_e_right_seed_for_core_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_mul_general(&(ws->op_e_right_core),
                       &(ws->raw_e_right_core), &(ws->raw_e_right_seed),
                       &(ws->center_cross));
  /*@ Assert rat_ellipse_conic_raw_e_core_add_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_e_right_core_for_core_add_frame_val_Z(
                ws, e, two, ev, twov, n, m)
  */
  rat_poly_add_general(&(ws->op_add_raw_e),
                       &(ws->raw_e_left), &(ws->raw_e_left_core),
                       &(ws->raw_e_right_core));
  /*@ Assert rat_ellipse_conic_raw_e_two_ready_val_Z(ev, twov, n, m) &&
              rat_ellipse_conic_raw_after_e_core_add_frame_val_Z(
                ws, e, two, ev, twov, n, m) &&
              rat_ellipse_conic_raw_e_two_workspace_val_Z(ws, n, m)
  */
  rat_poly_mul_general(&(ws->op_e_left_two),
                       &(ws->raw.E), &(ws->raw_e_left), two);

  /*@ Assert rat_ellipse_conic_raw_center_square_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_e_done_frame_val_Z(
                ws, e, two, ev, twov, n, m) &&
              rat_ellipse_conic_raw_neg_center_square_frame_val_Z(ws, ev, n, m) &&
              rat_ellipse_conic_raw_center_cross_square_frame_val_Z(ws, ev, n, m)
  */
  rat_poly_square_general(&(ws->op_square_neg_center),
                          &(ws->neg_center_dot2), &(ws->neg_center_dot));
  /*@ Assert rat_ellipse_conic_raw_center_square_ready_val_Z(ev, n, m) &&
              rat_ellipse_conic_raw_after_neg_center_square_frame_val_Z(ws, ev, n, m) &&
              rat_ellipse_conic_raw_center_cross_square_frame_val_Z(ws, ev, n, m)
  */
  rat_poly_square_general(&(ws->op_square_center_cross),
                          &(ws->center_cross2), &(ws->center_cross));
  /*@ Assert rat_ellipse_conic_raw_f_left1_direct_frame_val_Z(ws, ev, n, m)
  */
  rat_poly_mul_general(&(ws->op_square_center),
                       &(ws->raw_f_left1), &(ws->imag2),
                       &(ws->neg_center_dot2));
  /*@ Assert rat_ellipse_conic_raw_f_left2_direct_frame_val_Z(ws, ev, n, m)
  */
  rat_poly_mul_general(&(ws->op_mul_real_imag),
                       &(ws->raw_f_left2), &(ws->real2),
                       &(ws->center_cross2));
  /*@ Assert rat_ellipse_conic_raw_f_left_add_call_frame_val_Z(ws, ev, n, m)
  */
  rat_poly_add_general(&(ws->op_add_raw_f_left),
                       &(ws->raw_f_left), &(ws->raw_f_left1),
                       &(ws->raw_f_left2));
  /*@ Assert rat_ellipse_conic_raw_f_scale_call_frame_val_Z(ws, ev, n, m)
  */
  rat_poly_mul_general(&(ws->op_mul_raw_f_scale),
                       &(ws->raw_f_scale), &(ws->real2), &(ws->imag2));
  /*@ Assert rat_ellipse_conic_raw_f_tail_call_frame_val_Z(ws, ev, n, m)
  */
  rat_poly_mul_general(&(ws->op_norm_tail),
                       &(ws->raw_f_tail), &(ws->raw_f_scale),
                       &(ws->dir_norm2));
  /*@ Assert rat_ellipse_conic_raw_f_final_call_frame_val_Z(ws, ev, n, m)
  */
  rat_poly_sub_general(&(ws->op_raw_f),
                       &(ws->raw.F), &(ws->raw_f_left),
                       &(ws->raw_f_tail));

}


