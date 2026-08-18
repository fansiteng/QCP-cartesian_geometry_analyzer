#include "int_array_def.h"
struct rat_poly;
#include "rat_poly_ops.h"
#include "rat_poly_extra_iface.h"
#include "rat_geo_def.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.hyperbola_frame_lib_rebuild_from_ellipse */
/*@ Extern Coq (rat_hyperbola_store_Z :
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Assertion)
               (rat_hyperbola_param_result_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (rat_hyperbola_param_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (rat_hyperbola_param_constants_spec_R :
                  list Z -> list Z -> list Z -> list Z -> Prop)
               (rat_poly_two_spec_R : list Z -> list Z -> Prop)
               (rat_hyperbola_param_after_t2_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (rat_hyperbola_missed_point_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (hyperbola_missed_real_num_deg_Z : Z -> Z -> Z)
               (hyperbola_missed_real_den_deg_Z : Z -> Z -> Z)
               (hyperbola_missed_out_num_deg_Z : Z -> Z -> Z)
               (hyperbola_missed_out_den_deg_Z : Z -> Z -> Z)
               (hyperbola_missed_real_x_num_Z :
                  list Z -> list Z -> Z -> list Z)
               (hyperbola_missed_real_x_den_Z :
                  list Z -> list Z -> Z -> list Z)
               (hyperbola_missed_real_y_num_Z :
                  list Z -> list Z -> Z -> list Z)
               (hyperbola_missed_real_y_den_Z :
                  list Z -> list Z -> Z -> list Z)
               (hyperbola_missed_out_x_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_missed_out_x_den_Z :
                  list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_missed_out_y_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_missed_out_y_den_Z :
                  list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (rat_hyperbola_conic_raw_spec_R :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Prop)
               (hyperbola_square_num_Z : list Z -> Z -> list Z)
               (hyperbola_square_den_Z : list Z -> Z -> list Z)
               (hyperbola_square_num_deg_Z : Z -> Z -> Z)
               (hyperbola_square_den_deg_Z : Z -> Z -> Z)
               (hyperbola_raw_b_base_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_raw_b_base_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_raw_b_base_num_deg_Z : Z -> Z -> Z)
               (hyperbola_raw_b_base_den_deg_Z : Z -> Z -> Z)
               (hyperbola_dir_xy_num_Z : list Z -> list Z -> Z -> list Z)
               (hyperbola_dir_xy_den_Z : list Z -> list Z -> Z -> list Z)
               (hyperbola_dir_xy_num_deg_Z : Z -> Z -> Z)
               (hyperbola_dir_xy_den_deg_Z : Z -> Z -> Z)
               (hyperbola_raw_b_scaled_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_raw_b_scaled_den_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_raw_b_scaled_num_deg_Z : Z -> Z -> Z)
               (hyperbola_raw_b_scaled_den_deg_Z : Z -> Z -> Z)
               (hyperbola_raw_b_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (hyperbola_raw_b_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_raw_b_num_deg_Z : Z -> Z -> Z)
               (hyperbola_raw_b_den_deg_Z : Z -> Z -> Z)
               (rat_hyperbola_param_call_frame_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_workspace_undef_Z : Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_after_t2_workspace_Z :
                  Z -> list Z -> list Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_after_addsub_workspace_Z :
                  Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_after_mul_two_t_tail_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_y_tail_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_workspace_result_Z :
                  Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_result_frame_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_hyperbola_missed_point_result_frame_Z :
                  Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> Assertion)
               (rat_hyperbola_conic_raw_call_frame_Z :
                  Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_hyperbola_conic_raw_result_frame_Z :
                  Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_hyperbola_conic_coeffs_call_frame_Z :
                  Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> Assertion)
               (rat_hyperbola_conic_coeffs_result_frame_Z :
                  Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> Assertion)
               (rat_hyperbola_conic_raw_c_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
                (rat_hyperbola_conic_raw_c_resources_Z :
                   Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> Assertion)
               (rat_hyperbola_conic_raw_d_ready_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> Z -> Z -> Prop)
               (rat_hyperbola_conic_raw_d_resources_Z :
                    Z ->
                    list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> Z -> Z -> Assertion)
                (rat_hyperbola_conic_raw_e_tail_resources_Z :
                     Z -> Z -> Z -> Assertion)
                (rat_hyperbola_conic_raw_e_tail_ready_resources_Z :
                     Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> Z -> Z -> Assertion)
                 (rat_hyperbola_conic_raw_e_right_ready_Z :
                      list Z -> list Z -> list Z -> list Z ->
                      list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                      list Z -> list Z -> Z -> Z -> Prop)
                 (rat_hyperbola_conic_raw_e_add_ready_Z :
                      list Z -> list Z -> list Z -> list Z ->
                      list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                      list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
                  (rat_hyperbola_conic_raw_e_add_resources_Z :
                      Z -> Z -> Z -> Assertion)
                  (hyperbola_raw_e_right_core_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_e_right_core_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_e_left_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_e_left_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_e_right_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_e_right_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_e_left_num_Z :
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z ->
                       Z -> Z -> list Z)
                  (hyperbola_raw_e_left_den_Z :
                       list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z ->
                       Z -> Z -> list Z)
                  (hyperbola_raw_e_right_num_Z :
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z ->
                       Z -> Z -> list Z)
                  (hyperbola_raw_e_right_den_Z :
                       list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z ->
                       Z -> Z -> list Z)
                  (rat_hyperbola_conic_raw_f_square_dot_resources_Z :
                       Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       Z -> Z -> Assertion)
                  (rat_hyperbola_conic_raw_f_square_cross_resources_Z :
                       Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       Z -> Z -> Assertion)
                  (rat_hyperbola_conic_raw_f_ready_Z :
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       Z -> Z -> Prop)
               (rat_hyperbola_conic_raw_f_resources_Z :
                   Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> Assertion)
               (rat_hyperbola_conic_raw_pre_resources_Z :
                   Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z ->
                   Z -> Z -> Assertion)
               (rat_hyperbola_conic_raw_dir_norm_ready_resources_Z :
                   Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> Assertion)
               (rat_hyperbola_conic_raw_center_dot_ready_resources_Z :
                   Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> Assertion)
               (rat_hyperbola_conic_raw_pre_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z ->
                  Z -> Z -> Prop)
                  (rat_hyperbola_conic_raw_f_rest_resources_Z :
                       Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       list Z -> list Z -> list Z -> list Z ->
                       Z -> Z -> Assertion)
                  (hyperbola_raw_f_left1_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_left1_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_left2_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_left2_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_left_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_left_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_scale_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_scale_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_tail_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_tail_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_raw_f_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_real2_num_Z : list Z -> Z -> list Z)
                  (hyperbola_real2_den_Z : list Z -> Z -> list Z)
                  (hyperbola_imag2_num_Z : list Z -> Z -> list Z)
                  (hyperbola_imag2_den_Z : list Z -> Z -> list Z)
                (hyperbola_dir_norm2_num_deg_Z : Z -> Z -> Z)
                (hyperbola_dir_norm2_den_deg_Z : Z -> Z -> Z)
               (hyperbola_dir_norm2_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_dir_norm2_den_Z :
                    list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_neg_center_dot2_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_neg_center_dot2_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_neg_center_dot2_num_Z :
                    list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_neg_center_dot2_den_Z :
                    list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_center_cross2_num_deg_Z : Z -> Z -> Z)
                  (hyperbola_center_cross2_den_deg_Z : Z -> Z -> Z)
                  (hyperbola_center_cross2_num_Z :
                    list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_center_cross2_den_Z :
                    list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_raw_f_left1_num_Z :
                    list Z -> list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_raw_f_left1_den_Z :
                    list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_raw_f_left2_num_Z :
                    list Z -> list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_raw_f_left2_den_Z :
                    list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_raw_f_left_num_Z :
                    list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                    Z -> Z -> list Z)
                  (hyperbola_raw_f_left_den_Z :
                    list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_raw_f_scale_num_Z :
                    list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_raw_f_scale_den_Z :
                    list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_raw_f_tail_num_Z :
                    list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (hyperbola_raw_f_tail_den_Z :
                    list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                  (rat_hyperbola_conic_raw_d_seed_resources_Z :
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
               (rat_hyperbola_addsub_tmp_len_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_general_num_deg_Z : Z -> Z -> Z)
               (rat_poly_general_den_deg_Z : Z -> Z -> Z)
               (hyperbola_missed_real_num_deg_Z : Z -> Z -> Z)
               (hyperbola_missed_real_den_deg_Z : Z -> Z -> Z)
               (hyperbola_missed_out_num_deg_Z : Z -> Z -> Z)
               (hyperbola_missed_out_den_deg_Z : Z -> Z -> Z)
               (rat_poly_add_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
               (rat_poly_sub_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
                (rat_poly_mul_general_call_ready_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> Z -> Z -> Prop)
               (rat_poly_square_general_call_ready_Z :
                  list Z -> list Z -> Z -> Z -> Prop)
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
               (hyperbola_t2_num_Z : list Z -> Z -> list Z)
               (hyperbola_t2_den_Z : list Z -> Z -> list Z)
               (hyperbola_one_plus_t2_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_one_plus_t2_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_one_minus_t2_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_one_minus_t2_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_two_t_num_Z : list Z -> list Z -> Z -> list Z)
               (hyperbola_two_t_den_Z : list Z -> list Z -> Z -> list Z)
               (hyperbola_alpha_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_alpha_den_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_beta_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_beta_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_real_alpha_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_real_alpha_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_imag_beta_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (hyperbola_imag_beta_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_real_coord_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_real_coord_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_imag_coord_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_imag_coord_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (hyperbola_x_shift_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_x_shift_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_y_shift_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_y_shift_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_t2_num_deg_Z : Z -> Z -> Z)
               (hyperbola_t2_den_deg_Z : Z -> Z -> Z)
               (hyperbola_one_plus_t2_num_deg_Z : Z -> Z -> Z)
               (hyperbola_one_plus_t2_den_deg_Z : Z -> Z -> Z)
               (hyperbola_two_t_num_deg_Z : Z -> Z)
               (hyperbola_two_t_den_deg_Z : Z -> Z)
               (hyperbola_alpha_num_deg_Z : Z -> Z -> Z)
               (hyperbola_alpha_den_deg_Z : Z -> Z -> Z)
               (hyperbola_beta_num_deg_Z : Z -> Z -> Z)
               (hyperbola_beta_den_deg_Z : Z -> Z -> Z)
               (hyperbola_real_alpha_num_deg_Z : Z -> Z -> Z)
               (hyperbola_real_alpha_den_deg_Z : Z -> Z -> Z)
               (hyperbola_imag_beta_num_deg_Z : Z -> Z -> Z)
               (hyperbola_imag_beta_den_deg_Z : Z -> Z -> Z)
               (hyperbola_real_coord_num_deg_Z : Z -> Z -> Z)
               (hyperbola_real_coord_den_deg_Z : Z -> Z -> Z)
               (hyperbola_imag_coord_num_deg_Z : Z -> Z -> Z)
               (hyperbola_imag_coord_den_deg_Z : Z -> Z -> Z)
               (hyperbola_shift_num_deg_Z : Z -> Z -> Z)
               (hyperbola_shift_den_deg_Z : Z -> Z -> Z)
               (hyperbola_out_num_deg_Z : Z -> Z -> Z)
               (hyperbola_out_den_deg_Z : Z -> Z -> Z)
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
 * which is returned by rat_hyperbola_missed_point.
 */

struct rat_hyperbola rat_hyperbola_make(struct rat_point center,
                                    struct rat_poly real_scale,
                                    struct rat_poly imag_scale,
                                    struct rat_poly dir_x,
                                    struct rat_poly dir_y)
{
  struct rat_hyperbola e;
  e.center = center;
  e.real_scale = real_scale;
  e.imag_scale = imag_scale;
  e.dir_x = dir_x;
  e.dir_y = dir_y;
  return e;
}

void rat_hyperbola_param_point_impl(struct rat_hyperbola_param_workspace *ws,
                                  struct rat_hyperbola *h,
                                  struct rat_poly *t,
                                  struct rat_poly *one,
                                  struct rat_poly *two)
/*@ With n m
         cx_num cx_den cy_num cy_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den
         t_num t_den one_num one_den two_num two_den
    Require ws != 0 && h != 0 && t != 0 && one != 0 && two != 0 &&
            &(h->center) != 0 &&
            &(h->center.x) != 0 && &(h->center.y) != 0 &&
            &(h->real_scale) != 0 && &(h->imag_scale) != 0 &&
            &(h->dir_x) != 0 && &(h->dir_y) != 0 &&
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
            rat_hyperbola_param_call_ready_Z
              (cx_num, cx_den, cy_num, cy_den,
               one_num, one_den, two_num, two_den, t_num, t_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               n, m) &&
            rat_hyperbola_param_constants_spec_R(one_num, one_den, two_num, two_den) &&
            rat_hyperbola_param_call_frame_Z
              (ws, h, t, one, two,
               cx_num, cx_den, cy_num, cy_den,
               one_num, one_den, two_num, two_den, t_num, t_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               n, m)
    Ensure rat_hyperbola_param_result_frame_Z
             (ws, h, t, one, two,
              cx_num, cx_den, cy_num, cy_den,
              one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den,
              n, m)
*/
{
  rat_poly_square_general(&(ws->op_t2), &(ws->t2), t);
  /*@ Assert
        rat_hyperbola_param_after_t2_ready_Z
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
        rat_hyperbola_param_after_t2_workspace_Z(ws, t_num, t_den, n, m) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(t, n, m, t_num, t_den) *
        rat_poly_store_value_exists_Z(one, n, m, one_num, one_den) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den)
  */
  rat_poly_sub_general(&(ws->op_one_plus_t2),
                       &(ws->one_plus_t2), one, &(ws->t2));
  rat_poly_add_general(&(ws->op_one_minus_t2),
                       &(ws->one_minus_t2), one, &(ws->t2));
  /*@ Assert
        rat_hyperbola_param_after_t2_ready_Z
          (cx_num, cx_den, cy_num, cy_den,
           one_num, one_den, two_num, two_den, t_num, t_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           n, m) &&
        rat_poly_mul_general_call_ready_Z
          (two_num, two_den, t_num, t_den, n, m, n, m) &&
        rat_poly_div_general_call_ready_Z
          (hyperbola_one_minus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_one_minus_t2_den_Z(one_den, t_den, n, m),
           hyperbola_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_one_plus_t2_den_Z(one_den, t_den, n, m),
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
          (hyperbola_two_t_num_Z(two_num, t_num, n),
           hyperbola_two_t_den_Z(two_den, t_den, m),
           hyperbola_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_one_plus_t2_den_Z(one_den, t_den, n, m),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           rat_poly_sub_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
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
        rat_hyperbola_param_after_addsub_workspace_Z
          (ws, one_num, one_den, t_num, t_den, n, m) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(t, n, m, t_num, t_den) *
        rat_poly_store_value_exists_Z(one, n, m, one_num, one_den) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den)
  */

  rat_poly_mul_general(&(ws->op_two_t), &(ws->two_t), two, t);
  /*@ Assert
        rat_hyperbola_param_after_t2_ready_Z
          (cx_num, cx_den, cy_num, cy_den,
           one_num, one_den, two_num, two_den, t_num, t_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           n, m) &&
        rat_poly_div_general_call_ready_Z
          (hyperbola_one_minus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_one_minus_t2_den_Z(one_den, t_den, n, m),
           hyperbola_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_one_plus_t2_den_Z(one_den, t_den, n, m),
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
          (hyperbola_two_t_num_Z(two_num, t_num, n),
           hyperbola_two_t_den_Z(two_den, t_den, m),
           hyperbola_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_one_plus_t2_den_Z(one_den, t_den, n, m),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           rat_poly_sub_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) &&
        rat_poly_store_value_exists_Z
          (&(ws->two_t),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           hyperbola_two_t_num_Z(two_num, t_num, n),
           hyperbola_two_t_den_Z(two_den, t_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->one_plus_t2),
           rat_poly_sub_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           hyperbola_one_plus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_one_plus_t2_den_Z(one_den, t_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->one_minus_t2),
           rat_poly_add_general_num_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           hyperbola_one_minus_t2_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_one_minus_t2_den_Z(one_den, t_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->alpha),
           rat_poly_div_general_num_deg_Z
             (rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)))) *
        rat_poly_undef_exists_Z
          (&(ws->beta),
           rat_poly_div_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)))) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_alpha),
           rat_poly_general_num_deg_Z
             (rat_poly_add_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_general_den_deg_Z
             (rat_poly_add_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)))) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_beta),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z(n, m, n, m),
              rat_poly_sub_general_num_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z(n, m, n, m),
              rat_poly_sub_general_den_deg_Z
                (n, m, rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)))) *
        rat_hyperbola_param_after_mul_two_t_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den) *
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
          (hyperbola_alpha_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_alpha_den_Z
             (one_den, t_den, one_num, t_num, n, m),
           real_num, real_den,
            rat_poly_div_general_num_deg_Z
              (rat_poly_add_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))),
            rat_poly_div_general_den_deg_Z
              (rat_poly_add_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))),
           n, m) &&
        rat_poly_mul_general_call_ready_Z
          (hyperbola_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, n, m),
           hyperbola_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, n, m),
           imag_num, imag_den,
            rat_poly_div_general_num_deg_Z
              (rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m),
               rat_poly_sub_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))),
            rat_poly_div_general_den_deg_Z
              (rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m),
               rat_poly_sub_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))),
           n, m) &&
        rat_poly_store_value_exists_Z
          (&(ws->alpha),
           rat_poly_div_general_num_deg_Z
              (rat_poly_add_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
              (rat_poly_add_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_add_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))),
           hyperbola_alpha_num_Z
             (one_num, one_den, t_num, t_den, n, m),
           hyperbola_alpha_den_Z
             (one_den, t_den, one_num, t_num, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->beta),
           rat_poly_div_general_num_deg_Z
              (rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m),
               rat_poly_sub_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))),
           rat_poly_div_general_den_deg_Z
              (rat_poly_mul_general_num_deg_Z(n, m, n, m),
               rat_poly_mul_general_den_deg_Z(n, m, n, m),
               rat_poly_sub_general_num_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m)),
               rat_poly_sub_general_den_deg_Z
                 (n, m, rat_poly_square_general_num_deg_Z(n, m),
                  rat_poly_square_general_den_deg_Z(n, m))),
           hyperbola_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, n, m),
           hyperbola_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->real_alpha),
           rat_poly_mul_general_num_deg_Z
              (rat_poly_div_general_num_deg_Z
                 (rat_poly_add_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_add_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_div_general_den_deg_Z
                 (rat_poly_add_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_add_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               n, m),
            rat_poly_mul_general_den_deg_Z
              (rat_poly_div_general_num_deg_Z
                 (rat_poly_add_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_add_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_div_general_den_deg_Z
                 (rat_poly_add_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_add_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->imag_beta),
           rat_poly_mul_general_num_deg_Z
              (rat_poly_div_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_div_general_den_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               n, m),
            rat_poly_mul_general_den_deg_Z
              (rat_poly_div_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               rat_poly_div_general_den_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_real_alpha),
            rat_poly_general_num_deg_Z
              (rat_poly_div_general_num_deg_Z
                 (rat_poly_add_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_add_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               n),
            rat_poly_general_den_deg_Z
              (rat_poly_div_general_den_deg_Z
                 (rat_poly_add_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_add_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_imag_beta),
            rat_poly_general_num_deg_Z
              (rat_poly_div_general_num_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               n),
            rat_poly_general_den_deg_Z
              (rat_poly_div_general_den_deg_Z
                 (rat_poly_mul_general_num_deg_Z(n, m, n, m),
                  rat_poly_mul_general_den_deg_Z(n, m, n, m),
                  rat_poly_sub_general_num_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m)),
                  rat_poly_sub_general_den_deg_Z
                    (n, m, rat_poly_square_general_num_deg_Z(n, m),
                     rat_poly_square_general_den_deg_Z(n, m))),
               m)) *
        rat_hyperbola_param_after_mul_two_t_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den)
  */

  rat_poly_mul_general(&(ws->op_real_alpha),
                       &(ws->real_alpha), &(ws->alpha), &(h->real_scale));
  rat_poly_mul_general(&(ws->op_imag_beta),
                       &(ws->imag_beta), &(ws->beta), &(h->imag_scale));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_real_alpha_num_Z
             (one_num, one_den, t_num, t_den, real_num, n, m),
           hyperbola_real_alpha_den_Z
             (one_den, t_den, one_num, t_num, real_den, n, m),
           dir_x_num, dir_x_den,
           hyperbola_real_alpha_num_deg_Z(n, m),
           hyperbola_real_alpha_den_deg_Z(n, m),
           n, m) &&
        rat_poly_mul_general_call_ready_Z
          (hyperbola_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           hyperbola_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m),
           dir_y_num, dir_y_den,
           hyperbola_imag_beta_num_deg_Z(n, m),
           hyperbola_imag_beta_den_deg_Z(n, m),
           n, m) &&
        rat_poly_store_value_exists_Z
          (&(ws->real_alpha),
           hyperbola_real_alpha_num_deg_Z(n, m),
           hyperbola_real_alpha_den_deg_Z(n, m),
           hyperbola_real_alpha_num_Z
             (one_num, one_den, t_num, t_den, real_num, n, m),
           hyperbola_real_alpha_den_Z
             (one_den, t_den, one_num, t_num, real_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_beta),
           hyperbola_imag_beta_num_deg_Z(n, m),
           hyperbola_imag_beta_den_deg_Z(n, m),
           hyperbola_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           hyperbola_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->real_x),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_real_alpha_num_deg_Z(n, m),
              hyperbola_real_alpha_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_real_alpha_num_deg_Z(n, m),
              hyperbola_real_alpha_den_deg_Z(n, m),
              n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->imag_x),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_imag_beta_num_deg_Z(n, m),
              hyperbola_imag_beta_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_imag_beta_num_deg_Z(n, m),
              hyperbola_imag_beta_den_deg_Z(n, m),
              n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_real_x),
           rat_poly_general_num_deg_Z
             (hyperbola_real_alpha_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (hyperbola_real_alpha_den_deg_Z(n, m), m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_imag_x),
           rat_poly_general_num_deg_Z
             (hyperbola_imag_beta_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (hyperbola_imag_beta_den_deg_Z(n, m), m)) *
        rat_hyperbola_param_after_mul_two_t_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den)
  */

  rat_poly_mul_general(&(ws->op_real_x),
                       &(ws->real_x), &(ws->real_alpha), &(h->dir_x));
  rat_poly_mul_general(&(ws->op_imag_x),
                       &(ws->imag_x), &(ws->imag_beta), &(h->dir_y));
  /*@ Assert
        rat_poly_sub_general_call_ready_Z
          (hyperbola_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_x_num, n, m),
           hyperbola_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_x_den, n, m),
           hyperbola_imag_coord_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, dir_y_num, n, m),
           hyperbola_imag_coord_den_Z
             (two_den, t_den, one_num, one_den,
              t_num, imag_den, dir_y_den, n, m),
           hyperbola_real_coord_num_deg_Z(n, m),
           hyperbola_real_coord_den_deg_Z(n, m),
           hyperbola_imag_coord_num_deg_Z(n, m),
           hyperbola_imag_coord_den_deg_Z(n, m)) &&
        rat_poly_add_general_call_ready_Z
          (cx_num, cx_den,
           hyperbola_x_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_x_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m),
           n, m, hyperbola_shift_num_deg_Z(n, m),
           hyperbola_shift_den_deg_Z(n, m)) &&
        rat_poly_store_value_exists_Z
          (&(ws->real_x),
           hyperbola_real_coord_num_deg_Z(n, m),
           hyperbola_real_coord_den_deg_Z(n, m),
           hyperbola_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_x_num, n, m),
           hyperbola_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_x_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_x),
           hyperbola_imag_coord_num_deg_Z(n, m),
           hyperbola_imag_coord_den_deg_Z(n, m),
           hyperbola_imag_coord_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, dir_y_num, n, m),
           hyperbola_imag_coord_den_Z
             (two_den, t_den, one_num, one_den,
              t_num, imag_den, dir_y_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->x_shift),
           rat_poly_sub_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_x_shift),
           rat_poly_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m)),
           rat_poly_sub_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->out.x),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_x),
           rat_poly_general_num_deg_Z
             (n, hyperbola_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_hyperbola_param_y_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den)
  */
  rat_poly_sub_general(&(ws->op_x_shift),
                       &(ws->x_shift), &(ws->real_x), &(ws->imag_x));
  /*@ Assert
        rat_poly_add_general_call_ready_Z
          (cx_num, cx_den,
           hyperbola_x_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_x_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m),
           n, m, hyperbola_shift_num_deg_Z(n, m),
           hyperbola_shift_den_deg_Z(n, m)) &&
        rat_hyperbola_param_y_tail_Z(ws, n, m) *
        rat_poly_store_value_exists_Z
          (&(ws->x_shift),
           hyperbola_shift_num_deg_Z(n, m),
           hyperbola_shift_den_deg_Z(n, m),
           hyperbola_x_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_x_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->out.x),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_x),
           rat_poly_general_num_deg_Z
             (n, hyperbola_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den)
  */
  rat_poly_add_general(&(ws->op_out_x),
                       &(ws->out.x), &(h->center.x), &(ws->x_shift));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_real_alpha_num_Z
             (one_num, one_den, t_num, t_den, real_num, n, m),
           hyperbola_real_alpha_den_Z
             (one_den, t_den, one_num, t_num, real_den, n, m),
           dir_y_num, dir_y_den,
           hyperbola_real_alpha_num_deg_Z(n, m),
           hyperbola_real_alpha_den_deg_Z(n, m),
           n, m) &&
        rat_poly_mul_general_call_ready_Z
          (hyperbola_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           hyperbola_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m),
           dir_x_num, dir_x_den,
           hyperbola_imag_beta_num_deg_Z(n, m),
           hyperbola_imag_beta_den_deg_Z(n, m),
           n, m) &&
        rat_poly_undef_exists_Z
          (&(ws->out.y),
           hyperbola_out_num_deg_Z(n, m),
           hyperbola_out_den_deg_Z(n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->real_y),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_real_alpha_num_deg_Z(n, m),
              hyperbola_real_alpha_den_deg_Z(n, m), n, m),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_real_alpha_num_deg_Z(n, m),
              hyperbola_real_alpha_den_deg_Z(n, m), n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->imag_y),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_imag_beta_num_deg_Z(n, m),
              hyperbola_imag_beta_den_deg_Z(n, m), n, m),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_imag_beta_num_deg_Z(n, m),
              hyperbola_imag_beta_den_deg_Z(n, m), n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->y_shift),
           hyperbola_shift_num_deg_Z(n, m),
           hyperbola_shift_den_deg_Z(n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_real_y),
           rat_poly_general_num_deg_Z
             (hyperbola_real_alpha_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (hyperbola_real_alpha_den_deg_Z(n, m), m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_imag_y),
           rat_poly_general_num_deg_Z
             (hyperbola_imag_beta_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (hyperbola_imag_beta_den_deg_Z(n, m), m)) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_y_shift),
           rat_poly_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_y),
           rat_poly_general_num_deg_Z
             (n, hyperbola_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->real_alpha),
           hyperbola_real_alpha_num_deg_Z(n, m),
           hyperbola_real_alpha_den_deg_Z(n, m),
           hyperbola_real_alpha_num_Z
             (one_num, one_den, t_num, t_den, real_num, n, m),
           hyperbola_real_alpha_den_Z
             (one_den, t_den, one_num, t_num, real_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_beta),
           hyperbola_imag_beta_num_deg_Z(n, m),
           hyperbola_imag_beta_den_deg_Z(n, m),
           hyperbola_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           hyperbola_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m)) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den)
  */

  rat_poly_mul_general(&(ws->op_real_y),
                       &(ws->real_y), &(ws->real_alpha), &(h->dir_y));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           hyperbola_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m),
           dir_x_num, dir_x_den,
           hyperbola_imag_beta_num_deg_Z(n, m),
           hyperbola_imag_beta_den_deg_Z(n, m),
           n, m) &&
        rat_poly_store_value_exists_Z
          (&(ws->real_y),
           hyperbola_real_coord_num_deg_Z(n, m),
           hyperbola_real_coord_den_deg_Z(n, m),
           hyperbola_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_y_num, n, m),
           hyperbola_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_y_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_beta),
           hyperbola_imag_beta_num_deg_Z(n, m),
           hyperbola_imag_beta_den_deg_Z(n, m),
           hyperbola_imag_beta_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, n, m),
           hyperbola_imag_beta_den_Z
             (two_den, t_den, one_num, one_den, t_num, imag_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->imag_y),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_imag_beta_num_deg_Z(n, m),
              hyperbola_imag_beta_den_deg_Z(n, m), n, m),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_imag_beta_num_deg_Z(n, m),
              hyperbola_imag_beta_den_deg_Z(n, m), n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->y_shift),
           hyperbola_shift_num_deg_Z(n, m),
           hyperbola_shift_den_deg_Z(n, m)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_imag_y),
           rat_poly_general_num_deg_Z
             (hyperbola_imag_beta_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (hyperbola_imag_beta_den_deg_Z(n, m), m)) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_y_shift),
           rat_poly_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->out.y),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_y),
           rat_poly_general_num_deg_Z
             (n, hyperbola_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den)
  */
  rat_poly_mul_general(&(ws->op_imag_y),
                       &(ws->imag_y), &(ws->imag_beta), &(h->dir_x));
  /*@ Assert
        rat_poly_add_general_call_ready_Z
          (hyperbola_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_y_num, n, m),
           hyperbola_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_y_den, n, m),
           hyperbola_imag_coord_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, dir_x_num, n, m),
           hyperbola_imag_coord_den_Z
             (two_den, t_den, one_num, one_den,
              t_num, imag_den, dir_x_den, n, m),
           hyperbola_real_coord_num_deg_Z(n, m),
           hyperbola_real_coord_den_deg_Z(n, m),
           hyperbola_imag_coord_num_deg_Z(n, m),
           hyperbola_imag_coord_den_deg_Z(n, m)) &&
        rat_poly_add_general_call_ready_Z
          (cy_num, cy_den,
           hyperbola_y_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_y_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m),
           n, m, hyperbola_shift_num_deg_Z(n, m),
           hyperbola_shift_den_deg_Z(n, m)) &&
        rat_poly_store_value_exists_Z
          (&(ws->real_y),
           hyperbola_real_coord_num_deg_Z(n, m),
           hyperbola_real_coord_den_deg_Z(n, m),
           hyperbola_real_coord_num_Z
             (one_num, one_den, t_num, t_den, real_num, dir_y_num, n, m),
           hyperbola_real_coord_den_Z
             (one_den, t_den, one_num, t_num, real_den, dir_y_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag_y),
           hyperbola_imag_coord_num_deg_Z(n, m),
           hyperbola_imag_coord_den_deg_Z(n, m),
           hyperbola_imag_coord_num_Z
             (two_num, two_den, t_num, t_den,
              one_num, one_den, imag_num, dir_x_num, n, m),
           hyperbola_imag_coord_den_Z
             (two_den, t_den, one_num, one_den,
              t_num, imag_den, dir_x_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->y_shift),
           rat_poly_add_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_y_shift),
           rat_poly_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (hyperbola_real_coord_num_deg_Z(n, m),
              hyperbola_real_coord_den_deg_Z(n, m),
              hyperbola_imag_coord_num_deg_Z(n, m),
              hyperbola_imag_coord_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->out.y),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_y),
           rat_poly_general_num_deg_Z
             (n, hyperbola_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den)
  */
  rat_poly_add_general(&(ws->op_y_shift),
                       &(ws->y_shift), &(ws->real_y), &(ws->imag_y));
  /*@ Assert
        rat_poly_add_general_call_ready_Z
          (cy_num, cy_den,
           hyperbola_y_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_y_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m),
           n, m, hyperbola_shift_num_deg_Z(n, m),
           hyperbola_shift_den_deg_Z(n, m)) &&
        rat_poly_store_value_exists_Z
          (&(ws->y_shift),
           hyperbola_shift_num_deg_Z(n, m),
           hyperbola_shift_den_deg_Z(n, m),
           hyperbola_y_shift_num_Z
             (one_num, one_den, two_num, two_den, t_num, t_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_y_shift_den_Z
             (one_den, two_den, t_den, one_num, t_num,
              real_den, imag_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->out.y),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_y),
           rat_poly_general_num_deg_Z
             (n, hyperbola_shift_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (m, hyperbola_shift_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (n, m, hyperbola_shift_num_deg_Z(n, m),
              hyperbola_shift_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den)
  */
  rat_poly_add_general(&(ws->op_out_y),
                       &(ws->out.y), &(h->center.y), &(ws->y_shift));
  /*@ Assert
        rat_hyperbola_param_result_frame_Z
          (ws, h, t, one, two,
           cx_num, cx_den, cy_num, cy_den,
           one_num, one_den, two_num, two_den, t_num, t_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           n, m)
  */

  return;
}

struct rat_conic rat_hyperbola_conic_raw(struct rat_hyperbola_conic_workspace *ws,
                                         struct rat_hyperbola *h,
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
    Require ws != 0 && h != 0 && two != 0 &&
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
            rat_hyperbola_conic_raw_c_ready_Z
              (real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m) &&
            rat_hyperbola_conic_raw_d_ready_Z
              (cx_num, cx_den, cy_num, cy_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               two_num, two_den, n, m) &&
            rat_hyperbola_conic_raw_e_add_ready_Z
              (cx_num, cx_den, cy_num, cy_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               two_num, two_den, n, m) &&
            rat_hyperbola_conic_raw_f_ready_Z
              (cx_num, cx_den, cy_num, cy_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               n, m) &&
            rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
            rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
            rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
            rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
            rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
            rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den) *
            rat_poly_store_value_exists_Z(two, n, m, two_num, two_den) *
            rat_hyperbola_conic_raw_pre_resources_Z
              (ws,
               cx_num, cx_den, cy_num, cy_den,
               real_num, real_den, imag_num, imag_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               two_num, two_den, n, m)
    Ensure rat_hyperbola_conic_raw_spec_R
             (cx_num, cx_den, cy_num, cy_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den,
              raw_A_num, raw_A_den, raw_B_num, raw_B_den,
              raw_C_num, raw_C_den, raw_D_num, raw_D_den,
              raw_E_num, raw_E_den, raw_F_num, raw_F_den) &&
           rat_hyperbola_conic_raw_result_frame_Z
             (ws,
              raw_A_num_deg, raw_A_den_deg, raw_B_num_deg, raw_B_den_deg,
              raw_C_num_deg, raw_C_den_deg, raw_D_num_deg, raw_D_den_deg,
              raw_E_num_deg, raw_E_den_deg, raw_F_num_deg, raw_F_den_deg,
              cx_num, cx_den, cy_num, cy_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den,
              two_num, two_den, n, m)
*/
{
  rat_poly_square_general(&(ws->op_square_real),
                          &(ws->real2), &(h->real_scale));
  rat_poly_square_general(&(ws->op_square_imag),
                          &(ws->imag2), &(h->imag_scale));
  rat_poly_square_general(&(ws->op_square_dir_x),
                          &(ws->dir_x2), &(h->dir_x));
  rat_poly_square_general(&(ws->op_square_dir_y),
                          &(ws->dir_y2), &(h->dir_y));
  rat_poly_mul_general(&(ws->op_mul_dir_xy),
                       &(ws->dir_xy), &(h->dir_x), &(h->dir_y));
  rat_poly_add_general(&(ws->op_add_dir_norm),
                       &(ws->dir_norm), &(ws->dir_x2), &(ws->dir_y2));
  /*@ Assert
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(two, n, m, two_num, two_den) *
        rat_poly_store_value_exists_Z
          (&(ws->raw.A),
           hyperbola_raw_a_num_deg_Z(n, m),
           hyperbola_raw_a_den_deg_Z(n, m),
           hyperbola_raw_a_num_Z
             (real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_raw_a_den_Z
             (real_den, imag_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw.B),
           hyperbola_raw_b_num_deg_Z(n, m),
           hyperbola_raw_b_den_deg_Z(n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->real2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_x2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_y2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_xy),
           hyperbola_dir_xy_num_deg_Z(n, m),
           hyperbola_dir_xy_den_deg_Z(n, m),
           hyperbola_dir_xy_num_Z(dir_x_num, dir_y_num, n),
           hyperbola_dir_xy_den_Z(dir_x_den, dir_y_den, m)) *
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
        rat_poly_store_value_exists_Z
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
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_add_general_num_Z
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
              rat_poly_square_general_den_deg_Z(n, m))) *
        rat_hyperbola_conic_raw_d_resources_Z
          (ws,
           cx_num, cx_den, cy_num, cy_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           two_num, two_den, n, m) *
        rat_hyperbola_conic_raw_f_resources_Z
          (ws,
           cx_num, cx_den, cy_num, cy_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           n, m) *
        rat_hyperbola_conic_raw_e_tail_ready_resources_Z
          (ws,
           cx_num, cx_den, cy_num, cy_den,
           real_num, real_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           two_num, two_den, n, m) *
        rat_hyperbola_conic_raw_call_frame_Z
          (ws,
           cx_num, cx_den, cy_num, cy_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           two_num, two_den, n, m)
  */
  rat_poly_square_general(&(ws->op_square_dir_norm),
                          &(ws->dir_norm2), &(ws->dir_norm));

  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (dir_x_num, dir_x_den, cx_num, cx_den, n, m, n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_center_dot_x),
           rat_poly_general_num_deg_Z(n, n),
           rat_poly_general_den_deg_Z(m, m)) *
        rat_poly_undef_exists_Z
          (&(ws->center_dot_x),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den)
  */
  rat_poly_mul_general(&(ws->op_mul_center_dot_x),
                       &(ws->center_dot_x), &(h->dir_x), &(h->center.x));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (dir_y_num, dir_y_den, cy_num, cy_den, n, m, n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_center_dot_y),
           rat_poly_general_num_deg_Z(n, n),
           rat_poly_general_den_deg_Z(m, m)) *
        rat_poly_undef_exists_Z
          (&(ws->center_dot_y),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z
          (&(ws->center_dot_x),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           rat_poly_mul_general_num_Z(dir_x_num, cx_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, cx_den, m, m))
  */
  rat_poly_mul_general(&(ws->op_mul_center_dot_y),
                       &(ws->center_dot_y), &(h->dir_y), &(h->center.y));
  /*@ Assert rat_hyperbola_conic_raw_center_dot_ready_resources_Z
               (ws,
                cx_num, cx_den, cy_num, cy_den,
                dir_x_num, dir_x_den, dir_y_num, dir_y_den,
                n, m) */
  rat_poly_add_general(&(ws->op_add_center_dot),
                       &(ws->center_dot), &(ws->center_dot_x), &(ws->center_dot_y));
  /*@ Assert
        &(ws->neg_center_dot) != 0 &&
        &(ws->center_dot) != 0 &&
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
        rat_poly_store_value_exists_Z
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
              rat_poly_mul_general_den_deg_Z(n, m, n, m)),
           rat_poly_add_general_num_Z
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
              rat_poly_mul_general_den_deg_Z(n, m, n, m)))
  */
  rat_poly_neg(&(ws->neg_center_dot), &(ws->center_dot));

  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (dir_y_num, dir_y_den, cx_num, cx_den, n, m, n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_center_cross_x),
           rat_poly_general_num_deg_Z(n, n),
           rat_poly_general_den_deg_Z(m, m)) *
        rat_poly_undef_exists_Z
          (&(ws->center_cross_x),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
        rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den) *
        rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den)
  */
  rat_poly_mul_general(&(ws->op_mul_center_cross_x),
                       &(ws->center_cross_x), &(h->dir_y), &(h->center.x));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (dir_x_num, dir_x_den, cy_num, cy_den, n, m, n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_center_cross_y),
           rat_poly_general_num_deg_Z(n, n),
           rat_poly_general_den_deg_Z(m, m)) *
        rat_poly_undef_exists_Z
          (&(ws->center_cross_y),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m)) *
        rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
        rat_poly_store_value_exists_Z
          (&(ws->center_cross_x),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           rat_poly_mul_general_num_Z(dir_y_num, cx_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, cx_den, m, m))
  */
  rat_poly_mul_general(&(ws->op_mul_center_cross_y),
                       &(ws->center_cross_y), &(h->dir_x), &(h->center.y));
  /*@ Assert
        &(ws->op_sub_center_cross) != 0 &&
        &(ws->center_cross) != 0 &&
        &(ws->center_cross_x) != 0 &&
        &(ws->center_cross_y) != 0 &&
        rat_poly_sub_general_call_ready_Z
          (rat_poly_mul_general_num_Z(dir_y_num, cx_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, cx_den, m, m),
           rat_poly_mul_general_num_Z(dir_x_num, cy_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, cy_den, m, m),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m)) &&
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
        rat_poly_store_value_exists_Z
          (&(ws->center_cross_x),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           rat_poly_mul_general_num_Z(dir_y_num, cx_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, cx_den, m, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->center_cross_y),
           rat_poly_mul_general_num_deg_Z(n, m, n, m),
           rat_poly_mul_general_den_deg_Z(n, m, n, m),
           rat_poly_mul_general_num_Z(dir_x_num, cy_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, cy_den, m, m))
  */
  rat_poly_sub_general(&(ws->op_sub_center_cross),
                       &(ws->center_cross), &(ws->center_cross_x), &(ws->center_cross_y));

  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m),
           rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_a1),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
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
        rat_poly_store_value_exists_Z
          (&(ws->imag2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_x2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m))
  */
  rat_poly_mul_general(&(ws->op_mul_raw_a1),
                       &(ws->tmp1), &(ws->imag2), &(ws->dir_x2));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m),
           rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_a2),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m),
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
        rat_poly_store_value_exists_Z
          (&(ws->real2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_y2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m)) *
        rat_poly_store_value_exists_Z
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
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)))
  */
  rat_poly_mul_general(&(ws->op_mul_raw_a2),
                       &(ws->tmp2), &(ws->real2), &(ws->dir_y2));
  /*@ Assert
        &(ws->op_add_raw_a) != 0 &&
        &(ws->raw.A) != 0 &&
        &(ws->tmp1) != 0 &&
        &(ws->tmp2) != 0 &&
        rat_poly_add_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (hyperbola_real2_num_Z(real_num, n),
              rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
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
        rat_poly_store_value_exists_Z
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
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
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
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (hyperbola_real2_num_Z(real_num, n),
              rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
              rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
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
                 rat_poly_square_general_den_deg_Z(n, m))))
  */
  rat_poly_add_general(&(ws->op_add_raw_a),
                       &(ws->raw.A), &(ws->tmp1), &(ws->tmp2));
  /*@ Assert
        &(ws->op_sub_raw_b_base) != 0 &&
        &(ws->tmp3) != 0 &&
        &(ws->imag2) != 0 &&
        &(ws->real2) != 0 &&
        rat_poly_sub_general_call_ready_Z
          (hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m),
           hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m)) &&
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
        rat_poly_store_value_exists_Z
          (&(ws->imag2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->real2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m))
  */
  rat_poly_sub_general(&(ws->op_sub_raw_b_base),
                       &(ws->tmp3), &(ws->imag2), &(ws->real2));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (rat_poly_sub_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              hyperbola_imag2_den_Z(imag_den, m),
              hyperbola_real2_num_Z(real_num, n),
              hyperbola_real2_den_Z(real_den, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_sub_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              hyperbola_real2_den_Z(real_den, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           hyperbola_dir_xy_num_Z(dir_x_num, dir_y_num, n),
           hyperbola_dir_xy_den_Z(dir_x_den, dir_y_den, m),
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
           hyperbola_dir_xy_num_deg_Z(n, m),
           hyperbola_dir_xy_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_b_base),
           rat_poly_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              hyperbola_dir_xy_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_sub_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m)),
              hyperbola_dir_xy_den_deg_Z(n, m))) *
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
              hyperbola_dir_xy_num_deg_Z(n, m),
              hyperbola_dir_xy_den_deg_Z(n, m)),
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
              hyperbola_dir_xy_num_deg_Z(n, m),
              hyperbola_dir_xy_den_deg_Z(n, m))) *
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
           rat_poly_sub_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              hyperbola_imag2_den_Z(imag_den, m),
              hyperbola_real2_num_Z(real_num, n),
              hyperbola_real2_den_Z(real_den, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_sub_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              hyperbola_real2_den_Z(real_den, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_xy),
           hyperbola_dir_xy_num_deg_Z(n, m),
           hyperbola_dir_xy_den_deg_Z(n, m),
           hyperbola_dir_xy_num_Z(dir_x_num, dir_y_num, n),
           hyperbola_dir_xy_den_Z(dir_x_den, dir_y_den, m))
  */
  rat_poly_mul_general(&(ws->op_mul_raw_b_base),
                       &(ws->tmp4), &(ws->tmp3), &(ws->dir_xy));

  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m),
           dir_x_num, dir_x_den,
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_left_seed),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m), m)) *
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
           hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m)) *
        rat_poly_store_value_exists_Z
          (&(h->dir_x),
           n, m, dir_x_num, dir_x_den)
  */
  rat_poly_mul_general(&(ws->op_d_left_seed),
                       &(ws->raw_d_left_seed), &(ws->imag2), &(h->dir_x));
  /*@ Assert
        ws != 0 &&
        h != 0 &&
        &(ws->op_d_right_seed) != 0 &&
        &(ws->raw_d_right_seed) != 0 &&
        &(ws->real2) != 0 &&
        &(h->dir_y) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m),
           dir_y_num, dir_y_den,
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_right_seed),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m), m)) *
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
           hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m)) *
        rat_poly_store_value_exists_Z
          (&(h->dir_y), n, m, dir_y_num, dir_y_den)
  */
  rat_poly_mul_general(&(ws->op_d_right_seed),
                       &(ws->raw_d_right_seed), &(ws->real2), &(h->dir_y));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m),
           dir_x_num, dir_x_den,
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           n, m) &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              dir_x_num,
              rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              dir_x_den,
              rat_poly_square_general_den_deg_Z(n, m), m),
           hyperbola_neg_center_dot_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_neg_center_dot_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           hyperbola_center_dot_num_deg_Z(n, m),
           hyperbola_center_dot_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_left_core),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_den_deg_Z(n, m))) *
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
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m))) *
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
             (hyperbola_imag2_num_Z(imag_num, n),
              dir_x_num,
              rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              dir_x_den,
              rat_poly_square_general_den_deg_Z(n, m), m)) *
        rat_poly_store_value_exists_Z
          (&(ws->neg_center_dot),
           hyperbola_center_dot_num_deg_Z(n, m),
           hyperbola_center_dot_den_deg_Z(n, m),
           hyperbola_neg_center_dot_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_neg_center_dot_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_mul_general(&(ws->op_d_left_core),
                       &(ws->raw_d_left_core), &(ws->raw_d_left_seed),
                       &(ws->neg_center_dot));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_raw_d_left_core_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_raw_d_left_core_den_Z
             (cx_den, cy_den, imag_den, dir_x_den, dir_y_den, n, m),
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
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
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
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           hyperbola_raw_d_left_core_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_raw_d_left_core_den_Z
             (cx_den, cy_den, imag_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_store_value_exists_Z
          (two, n, m, two_num, two_den)
  */
  rat_poly_mul_general(&(ws->op_d_left_two),
                       &(ws->raw_d_left), &(ws->raw_d_left_core), two);
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (hyperbola_real2_num_Z(real_num, n),
              dir_y_num,
              rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
              dir_y_den,
              rat_poly_square_general_den_deg_Z(n, m), m),
           hyperbola_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_center_cross_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           hyperbola_center_cross_num_deg_Z(n, m),
           hyperbola_center_cross_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_right_core),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_den_deg_Z(n, m))) *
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
              hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m))) *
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
             (hyperbola_real2_num_Z(real_num, n),
              dir_y_num,
              rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
              dir_y_den,
              rat_poly_square_general_den_deg_Z(n, m), m)) *
        rat_poly_store_value_exists_Z
          (&(ws->center_cross),
           hyperbola_center_cross_num_deg_Z(n, m),
           hyperbola_center_cross_den_deg_Z(n, m),
           hyperbola_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_center_cross_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_mul_general(&(ws->op_d_right_core),
                       &(ws->raw_d_right_core), &(ws->raw_d_right_seed),
                       &(ws->center_cross));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_raw_d_right_core_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              real_num, real_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_raw_d_right_core_den_Z
             (cx_den, cy_den, real_den, dir_x_den, dir_y_den, n, m),
           two_num, two_den,
           hyperbola_raw_d_core_num_deg_Z(n, m),
           hyperbola_raw_d_core_den_deg_Z(n, m),
           n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_d_right_two),
           rat_poly_general_num_deg_Z
             (hyperbola_raw_d_core_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (hyperbola_raw_d_core_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->raw_d_right),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_raw_d_core_num_deg_Z(n, m),
              hyperbola_raw_d_core_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_raw_d_core_num_deg_Z(n, m),
              hyperbola_raw_d_core_den_deg_Z(n, m),
              n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->raw_d_right_core),
           hyperbola_raw_d_core_num_deg_Z(n, m),
           hyperbola_raw_d_core_den_deg_Z(n, m),
           hyperbola_raw_d_right_core_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              real_num, real_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_raw_d_right_core_den_Z
             (cx_den, cy_den, real_den, dir_x_den, dir_y_den, n, m)) *
        rat_poly_store_value_exists_Z
          (two, n, m, two_num, two_den)
  */
  rat_poly_mul_general(&(ws->op_d_right_two),
                       &(ws->raw_d_right), &(ws->raw_d_right_core), two);

  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m),
           rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_c1),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m),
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
        rat_poly_store_value_exists_Z
          (&(ws->imag2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_y2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
           rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m))
  */
  rat_poly_mul_general(&(ws->op_mul_raw_c1),
                       &(ws->raw_c_left), &(ws->imag2), &(ws->dir_y2));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m),
           rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_raw_c2),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m),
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
        rat_poly_store_value_exists_Z
          (&(ws->real2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_x2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
           rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m)) *
        rat_poly_store_value_exists_Z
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
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)))
  */
  rat_poly_mul_general(&(ws->op_mul_raw_c2),
                       &(ws->raw_c_right), &(ws->real2), &(ws->dir_x2));
  /*@ Assert
        &(ws->op_add_raw_c) != 0 &&
        &(ws->raw.C) != 0 &&
        &(ws->raw_c_left) != 0 &&
        &(ws->raw_c_right) != 0 &&
        rat_poly_add_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (hyperbola_real2_num_Z(real_num, n),
              rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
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
        rat_poly_store_value_exists_Z(&(ws->raw_c_left),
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
           rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              rat_poly_mul_general_num_Z(dir_y_num, dir_y_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              rat_poly_mul_general_den_Z(dir_y_den, dir_y_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z(&(ws->raw_c_right),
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
           rat_poly_mul_general_num_Z
             (hyperbola_real2_num_Z(real_num, n),
              rat_poly_mul_general_num_Z(dir_x_num, dir_x_num, n, n),
              rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
              rat_poly_mul_general_den_Z(dir_x_den, dir_x_den, m, m),
              rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m)))
  */
  rat_poly_add_general(&(ws->op_add_raw_c),
                       &(ws->raw.C), &(ws->raw_c_left), &(ws->raw_c_right));

  /*@ Assert
        ws != 0 &&
        h != 0 &&
        &(ws->op_scaled_dir) != 0 &&
        &(ws->tmp1) != 0 &&
        &(ws->imag2) != 0 &&
        &(h->dir_y) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m),
           dir_y_num, dir_y_den,
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_scaled_dir),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->tmp1),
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
           hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m)) *
        rat_poly_store_value_exists_Z
          (&(h->dir_y),
           n, m, dir_y_num, dir_y_den)
  */
  rat_poly_mul_general(&(ws->op_scaled_dir),
                       &(ws->tmp1), &(ws->imag2), &(h->dir_y));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              dir_y_num,
              rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              dir_y_den,
              rat_poly_square_general_den_deg_Z(n, m), m),
           hyperbola_neg_center_dot_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_neg_center_dot_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           hyperbola_center_dot_num_deg_Z(n, m),
           hyperbola_center_dot_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_linear_center),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->tmp2),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->tmp1),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              dir_y_num,
              rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              dir_y_den,
              rat_poly_square_general_den_deg_Z(n, m), m)) *
        rat_poly_store_value_exists_Z
          (&(ws->neg_center_dot),
           hyperbola_center_dot_num_deg_Z(n, m),
           hyperbola_center_dot_den_deg_Z(n, m),
           hyperbola_neg_center_dot_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_neg_center_dot_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_mul_general(&(ws->op_linear_center),
                       &(ws->tmp2), &(ws->tmp1), &(ws->neg_center_dot));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z
                (hyperbola_imag2_num_Z(imag_num, n),
                 dir_y_num,
                 rat_poly_square_general_num_deg_Z(n, m), n),
              hyperbola_neg_center_dot_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z
                (hyperbola_imag2_den_Z(imag_den, m),
                 dir_y_den,
                 rat_poly_square_general_den_deg_Z(n, m), m),
              hyperbola_neg_center_dot_den_Z
                (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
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
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_double_e_left),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              m)) *
        rat_poly_undef_exists_Z
          (&(ws->tmp3),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->tmp2),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z
                (hyperbola_imag2_num_Z(imag_num, n),
                 dir_y_num,
                 rat_poly_square_general_num_deg_Z(n, m), n),
              hyperbola_neg_center_dot_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z
                (hyperbola_imag2_den_Z(imag_den, m),
                 dir_y_den,
                 rat_poly_square_general_den_deg_Z(n, m), m),
              hyperbola_neg_center_dot_den_Z
                (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_dot_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (two, n, m, two_num, two_den)
  */
  rat_poly_mul_general(&(ws->op_double_e_left),
                       &(ws->tmp3), &(ws->tmp2), two);

  /*@ Assert
        rat_hyperbola_conic_raw_e_tail_ready_resources_Z
          (ws,
           cx_num, cx_den, cy_num, cy_den,
           real_num, real_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           two_num, two_den, n, m)
  */

  /*@ Assert
        ws != 0 &&
        h != 0 &&
        &(ws->op_scaled_dir) != 0 &&
        &(ws->tmp4) != 0 &&
        &(ws->real2) != 0 &&
        &(h->dir_x) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m),
           dir_x_num, dir_x_den,
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_scaled_dir),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m), m)) *
        rat_poly_undef_exists_Z
          (&(ws->tmp4),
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
           hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m)) *
        rat_poly_store_value_exists_Z
          (&(h->dir_x),
           n, m, dir_x_num, dir_x_den)
  */
  rat_poly_mul_general(&(ws->op_scaled_dir),
                       &(ws->tmp4), &(ws->real2), &(h->dir_x));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (hyperbola_real2_num_Z(real_num, n),
              dir_x_num,
              rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
              dir_x_den,
              rat_poly_square_general_den_deg_Z(n, m), m),
           hyperbola_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_center_cross_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           hyperbola_center_cross_num_deg_Z(n, m),
           hyperbola_center_cross_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_linear_center),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->tmp5),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->tmp4),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              n, m),
           rat_poly_mul_general_num_Z
             (hyperbola_real2_num_Z(real_num, n),
              dir_x_num,
              rat_poly_square_general_num_deg_Z(n, m), n),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
              dir_x_den,
              rat_poly_square_general_den_deg_Z(n, m), m)) *
        rat_poly_store_value_exists_Z
          (&(ws->center_cross),
           hyperbola_center_cross_num_deg_Z(n, m),
           hyperbola_center_cross_den_deg_Z(n, m),
           hyperbola_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_center_cross_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_mul_general(&(ws->op_linear_center),
                       &(ws->tmp5), &(ws->tmp4), &(ws->center_cross));
  /*@ Assert
        rat_poly_square_general_call_ready_Z
          (hyperbola_neg_center_dot_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_neg_center_dot_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           hyperbola_center_dot_num_deg_Z(n, m),
           hyperbola_center_dot_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_square_neg_center),
           hyperbola_center_dot_num_deg_Z(n, m),
           hyperbola_center_dot_den_deg_Z(n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->neg_center_dot2),
           rat_poly_square_general_num_deg_Z
             (hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m)),
           rat_poly_square_general_den_deg_Z
             (hyperbola_center_dot_num_deg_Z(n, m),
              hyperbola_center_dot_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->neg_center_dot),
           hyperbola_center_dot_num_deg_Z(n, m),
           hyperbola_center_dot_den_deg_Z(n, m),
           hyperbola_neg_center_dot_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_neg_center_dot_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_square_general(&(ws->op_square_neg_center),
                          &(ws->neg_center_dot2), &(ws->neg_center_dot));
  /*@ Assert
        rat_poly_square_general_call_ready_Z
          (hyperbola_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_center_cross_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           hyperbola_center_cross_num_deg_Z(n, m),
           hyperbola_center_cross_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_square_center_cross),
           hyperbola_center_cross_num_deg_Z(n, m),
           hyperbola_center_cross_den_deg_Z(n, m)) *
        rat_poly_undef_exists_Z
          (&(ws->center_cross2),
           rat_poly_square_general_num_deg_Z
             (hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m)),
           rat_poly_square_general_den_deg_Z
             (hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->center_cross),
           hyperbola_center_cross_num_deg_Z(n, m),
           hyperbola_center_cross_den_deg_Z(n, m),
           hyperbola_center_cross_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_center_cross_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_square_general(&(ws->op_square_center_cross),
                          &(ws->center_cross2), &(ws->center_cross));
  /*@ Assert
        two != 0 &&
        &(ws->op_double_e_right) != 0 &&
        &(ws->tmp6) != 0 &&
        &(ws->tmp5) != 0 &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z
                (hyperbola_real2_num_Z(real_num, n),
                 dir_x_num,
                 rat_poly_square_general_num_deg_Z(n, m), n),
              hyperbola_center_cross_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z
                (hyperbola_real2_den_Z(real_den, m),
                 dir_x_den,
                 rat_poly_square_general_den_deg_Z(n, m), m),
              hyperbola_center_cross_den_Z
                (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_den_deg_Z(n, m)),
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
              hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m)),
           n, m) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_double_e_right),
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
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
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
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              m)) *
        rat_poly_undef_exists_Z
          (&(ws->tmp6),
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
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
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
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->tmp5),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m),
              hyperbola_center_cross_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z
                (hyperbola_real2_num_Z(real_num, n),
                 dir_x_num,
                 rat_poly_square_general_num_deg_Z(n, m), n),
              hyperbola_center_cross_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z
                (hyperbola_real2_den_Z(real_den, m),
                 dir_x_den,
                 rat_poly_square_general_den_deg_Z(n, m), m),
              hyperbola_center_cross_den_Z
                (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 n, m),
              hyperbola_center_cross_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (two, n, m, two_num, two_den)
  */
  rat_poly_mul_general(&(ws->op_double_e_right),
                       &(ws->tmp6), &(ws->tmp5), two);
  /*@ Assert
        rat_poly_add_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z
                (rat_poly_mul_general_num_Z
                   (hyperbola_imag2_num_Z(imag_num, n),
                    dir_y_num,
                    rat_poly_square_general_num_deg_Z(n, m), n),
                 hyperbola_neg_center_dot_num_Z
                   (cx_num, cx_den, cy_num, cy_den,
                    dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
                 rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_num_deg_Z(n, m)),
              two_num,
              rat_poly_mul_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              n),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z
                (rat_poly_mul_general_den_Z
                   (hyperbola_imag2_den_Z(imag_den, m),
                    dir_y_den,
                    rat_poly_square_general_den_deg_Z(n, m), m),
                 hyperbola_neg_center_dot_den_Z
                   (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              two_den,
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              m),
           rat_poly_mul_general_num_Z
             (rat_poly_mul_general_num_Z
                (rat_poly_mul_general_num_Z
                   (hyperbola_real2_num_Z(real_num, n),
                    dir_x_num,
                    rat_poly_square_general_num_deg_Z(n, m), n),
                 hyperbola_center_cross_num_Z
                   (cx_num, cx_den, cy_num, cy_den,
                    dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
                 rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_cross_num_deg_Z(n, m)),
              two_num,
              rat_poly_mul_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              n),
           rat_poly_mul_general_den_Z
             (rat_poly_mul_general_den_Z
                (rat_poly_mul_general_den_Z
                   (hyperbola_real2_den_Z(real_den, m),
                    dir_x_den,
                    rat_poly_square_general_den_deg_Z(n, m), m),
                 hyperbola_center_cross_den_Z
                   (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              two_den,
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              m),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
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
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_dot_num_deg_Z(n, m),
                 hyperbola_center_dot_den_deg_Z(n, m)),
              n, m),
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
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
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
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 rat_poly_mul_general_den_deg_Z
                   (rat_poly_square_general_num_deg_Z(n, m),
                    rat_poly_square_general_den_deg_Z(n, m),
                    n, m),
                 hyperbola_center_cross_num_deg_Z(n, m),
                 hyperbola_center_cross_den_deg_Z(n, m)),
              n, m)) &&
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_add_raw_e),
           rat_poly_general_num_deg_Z
             (hyperbola_raw_e_left_num_deg_Z(n, m),
              hyperbola_raw_e_right_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (hyperbola_raw_e_left_den_deg_Z(n, m),
              hyperbola_raw_e_right_den_deg_Z(n, m)),
           rat_poly_add_general_num_deg_Z
             (hyperbola_raw_e_left_num_deg_Z(n, m),
              hyperbola_raw_e_left_den_deg_Z(n, m),
              hyperbola_raw_e_right_num_deg_Z(n, m),
              hyperbola_raw_e_right_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw.h),
           rat_poly_add_general_num_deg_Z
             (hyperbola_raw_e_left_num_deg_Z(n, m),
              hyperbola_raw_e_left_den_deg_Z(n, m),
              hyperbola_raw_e_right_num_deg_Z(n, m),
              hyperbola_raw_e_right_den_deg_Z(n, m)),
           rat_poly_add_general_den_deg_Z
             (hyperbola_raw_e_left_num_deg_Z(n, m),
              hyperbola_raw_e_left_den_deg_Z(n, m),
              hyperbola_raw_e_right_num_deg_Z(n, m),
              hyperbola_raw_e_right_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->tmp3),
           hyperbola_raw_e_left_num_deg_Z(n, m),
           hyperbola_raw_e_left_den_deg_Z(n, m),
           hyperbola_raw_e_left_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den,
              two_num, n, m),
           hyperbola_raw_e_left_den_Z
             (cx_den, cy_den, imag_den,
              dir_x_den, dir_y_den, two_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->tmp6),
           hyperbola_raw_e_right_num_deg_Z(n, m),
           hyperbola_raw_e_right_den_deg_Z(n, m),
           hyperbola_raw_e_right_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              real_num, real_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den,
              two_num, n, m),
           hyperbola_raw_e_right_den_Z
             (cx_den, cy_den, real_den,
              dir_x_den, dir_y_den, two_den, n, m))
  */
  rat_poly_add_general(&(ws->op_add_raw_e),
                       &(ws->raw.h), &(ws->tmp3), &(ws->tmp6));

  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_imag2_num_Z(imag_num, n), hyperbola_imag2_den_Z(imag_den, m),
           hyperbola_neg_center_dot2_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_neg_center_dot2_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           rat_poly_square_general_num_deg_Z(n, m), rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_neg_center_dot2_num_deg_Z(n, m),
           hyperbola_neg_center_dot2_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_square_center),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              hyperbola_neg_center_dot2_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_neg_center_dot2_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_f_left1),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_neg_center_dot2_num_deg_Z(n, m),
              hyperbola_neg_center_dot2_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_neg_center_dot2_num_deg_Z(n, m),
              hyperbola_neg_center_dot2_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->imag2),
           rat_poly_square_general_num_deg_Z(n, m), rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->neg_center_dot2),
           hyperbola_neg_center_dot2_num_deg_Z(n, m),
           hyperbola_neg_center_dot2_den_deg_Z(n, m),
           hyperbola_neg_center_dot2_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_neg_center_dot2_den_Z(cy_den, cx_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_mul_general(&(ws->op_square_center),
                       &(ws->raw_f_left1), &(ws->imag2),
                       &(ws->neg_center_dot2));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_real2_num_Z(real_num, n), hyperbola_real2_den_Z(real_den, m),
           hyperbola_center_cross2_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_center_cross2_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
           rat_poly_square_general_num_deg_Z(n, m), rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_center_cross2_num_deg_Z(n, m),
           hyperbola_center_cross2_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_real_imag),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              hyperbola_center_cross2_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_center_cross2_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_f_left2),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_center_cross2_num_deg_Z(n, m),
              hyperbola_center_cross2_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_center_cross2_num_deg_Z(n, m),
              hyperbola_center_cross2_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->real2),
           rat_poly_square_general_num_deg_Z(n, m), rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->center_cross2),
           hyperbola_center_cross2_num_deg_Z(n, m),
           hyperbola_center_cross2_den_deg_Z(n, m),
           hyperbola_center_cross2_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_center_cross2_den_Z
             (cx_den, cy_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_mul_general(&(ws->op_mul_real_imag),
                       &(ws->raw_f_left2), &(ws->real2), &(ws->center_cross2));
  /*@ Assert
        rat_poly_add_general_call_ready_Z
          (rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              hyperbola_neg_center_dot2_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              hyperbola_neg_center_dot2_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              hyperbola_neg_center_dot2_den_Z
                (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_neg_center_dot2_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (hyperbola_real2_num_Z(real_num, n),
              hyperbola_center_cross2_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              hyperbola_center_cross2_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
              hyperbola_center_cross2_den_Z
                (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_center_cross2_den_deg_Z(n, m)),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_neg_center_dot2_num_deg_Z(n, m),
              hyperbola_neg_center_dot2_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_neg_center_dot2_num_deg_Z(n, m),
              hyperbola_neg_center_dot2_den_deg_Z(n, m)),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_center_cross2_num_deg_Z(n, m),
              hyperbola_center_cross2_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_center_cross2_num_deg_Z(n, m),
              hyperbola_center_cross2_den_deg_Z(n, m))) &&
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_add_raw_f_left),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_neg_center_dot2_num_deg_Z(n, m),
                 hyperbola_neg_center_dot2_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_center_cross2_num_deg_Z(n, m),
                 hyperbola_center_cross2_den_deg_Z(n, m))),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_neg_center_dot2_num_deg_Z(n, m),
                 hyperbola_neg_center_dot2_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_center_cross2_num_deg_Z(n, m),
                 hyperbola_center_cross2_den_deg_Z(n, m))),
           rat_poly_add_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_neg_center_dot2_num_deg_Z(n, m),
                 hyperbola_neg_center_dot2_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_neg_center_dot2_num_deg_Z(n, m),
                 hyperbola_neg_center_dot2_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_center_cross2_num_deg_Z(n, m),
                 hyperbola_center_cross2_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_center_cross2_num_deg_Z(n, m),
                 hyperbola_center_cross2_den_deg_Z(n, m)))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_f_left),
           rat_poly_add_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_neg_center_dot2_num_deg_Z(n, m),
                 hyperbola_neg_center_dot2_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_neg_center_dot2_num_deg_Z(n, m),
                 hyperbola_neg_center_dot2_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_center_cross2_num_deg_Z(n, m),
                 hyperbola_center_cross2_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_center_cross2_num_deg_Z(n, m),
                 hyperbola_center_cross2_den_deg_Z(n, m))),
           rat_poly_add_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_neg_center_dot2_num_deg_Z(n, m),
                 hyperbola_neg_center_dot2_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_neg_center_dot2_num_deg_Z(n, m),
                 hyperbola_neg_center_dot2_den_deg_Z(n, m)),
              rat_poly_mul_general_num_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_center_cross2_num_deg_Z(n, m),
                 hyperbola_center_cross2_den_deg_Z(n, m)),
              rat_poly_mul_general_den_deg_Z
                (rat_poly_square_general_num_deg_Z(n, m),
                 rat_poly_square_general_den_deg_Z(n, m),
                 hyperbola_center_cross2_num_deg_Z(n, m),
                 hyperbola_center_cross2_den_deg_Z(n, m)))) *
        rat_poly_store_value_exists_Z
          (&(ws->raw_f_left1),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_neg_center_dot2_num_deg_Z(n, m),
              hyperbola_neg_center_dot2_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_neg_center_dot2_num_deg_Z(n, m),
              hyperbola_neg_center_dot2_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (hyperbola_imag2_num_Z(imag_num, n),
              hyperbola_neg_center_dot2_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              hyperbola_neg_center_dot2_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_imag2_den_Z(imag_den, m),
              hyperbola_neg_center_dot2_den_Z
                (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_neg_center_dot2_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->raw_f_left2),
           rat_poly_mul_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_center_cross2_num_deg_Z(n, m),
              hyperbola_center_cross2_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_center_cross2_num_deg_Z(n, m),
              hyperbola_center_cross2_den_deg_Z(n, m)),
           rat_poly_mul_general_num_Z
             (hyperbola_real2_num_Z(real_num, n),
              hyperbola_center_cross2_num_Z
                (cx_num, cx_den, cy_num, cy_den,
                 dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
              rat_poly_square_general_num_deg_Z(n, m),
              hyperbola_center_cross2_num_deg_Z(n, m)),
           rat_poly_mul_general_den_Z
             (hyperbola_real2_den_Z(real_den, m),
              hyperbola_center_cross2_den_Z
                (cx_den, cy_den, dir_x_den, dir_y_den, n, m),
              rat_poly_square_general_den_deg_Z(n, m),
              hyperbola_center_cross2_den_deg_Z(n, m)))
  */
  rat_poly_add_general(&(ws->op_add_raw_f_left),
                       &(ws->raw_f_left), &(ws->raw_f_left1), &(ws->raw_f_left2));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m),
           hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_mul_real_imag),
           rat_poly_general_num_deg_Z
             (rat_poly_square_general_num_deg_Z(n, m),
              rat_poly_square_general_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (rat_poly_square_general_den_deg_Z(n, m),
              rat_poly_square_general_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_f_scale),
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
        rat_poly_store_value_exists_Z
          (&(ws->real2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_real2_num_Z(real_num, n),
           hyperbola_real2_den_Z(real_den, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->imag2),
           rat_poly_square_general_num_deg_Z(n, m),
           rat_poly_square_general_den_deg_Z(n, m),
           hyperbola_imag2_num_Z(imag_num, n),
           hyperbola_imag2_den_Z(imag_den, m))
  */
  rat_poly_mul_general(&(ws->op_mul_real_imag),
                       &(ws->raw_f_scale), &(ws->real2), &(ws->imag2));
  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (hyperbola_raw_f_scale_num_Z(real_num, imag_num, n, m),
           hyperbola_raw_f_scale_den_Z(real_den, imag_den, n, m),
           hyperbola_dir_norm2_num_Z(dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_dir_norm2_den_Z(dir_x_den, dir_y_den, n, m),
           hyperbola_raw_f_scale_num_deg_Z(n, m), hyperbola_raw_f_scale_den_deg_Z(n, m),
           hyperbola_dir_norm2_num_deg_Z(n, m),
           hyperbola_dir_norm2_den_deg_Z(n, m)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_norm_tail),
           rat_poly_general_num_deg_Z
             (hyperbola_raw_f_scale_num_deg_Z(n, m),
              hyperbola_dir_norm2_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (hyperbola_raw_f_scale_den_deg_Z(n, m),
              hyperbola_dir_norm2_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw_f_tail),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_raw_f_scale_num_deg_Z(n, m),
              hyperbola_raw_f_scale_den_deg_Z(n, m),
              hyperbola_dir_norm2_num_deg_Z(n, m),
              hyperbola_dir_norm2_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_raw_f_scale_num_deg_Z(n, m),
              hyperbola_raw_f_scale_den_deg_Z(n, m),
              hyperbola_dir_norm2_num_deg_Z(n, m),
              hyperbola_dir_norm2_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->raw_f_scale),
           hyperbola_raw_f_scale_num_deg_Z(n, m), hyperbola_raw_f_scale_den_deg_Z(n, m),
           hyperbola_raw_f_scale_num_Z(real_num, imag_num, n, m),
           hyperbola_raw_f_scale_den_Z(real_den, imag_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->dir_norm2),
           hyperbola_dir_norm2_num_deg_Z(n, m),
           hyperbola_dir_norm2_den_deg_Z(n, m),
           hyperbola_dir_norm2_num_Z(dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_dir_norm2_den_Z(dir_x_den, dir_y_den, n, m))
  */
  rat_poly_mul_general(&(ws->op_norm_tail),
                       &(ws->raw_f_tail), &(ws->raw_f_scale), &(ws->dir_norm2));
  /*@ Assert
        rat_poly_sub_general_call_ready_Z
          (hyperbola_raw_f_left_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_raw_f_left_den_Z
             (cx_den, cy_den, real_den, imag_den,
              dir_x_den, dir_y_den, n, m),
           hyperbola_raw_f_tail_num_Z
             (real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_raw_f_tail_den_Z
             (real_den, imag_den, dir_x_den, dir_y_den, n, m),
           hyperbola_raw_f_left_num_deg_Z(n, m), hyperbola_raw_f_left_den_deg_Z(n, m),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_raw_f_scale_num_deg_Z(n, m),
              hyperbola_raw_f_scale_den_deg_Z(n, m),
              hyperbola_dir_norm2_num_deg_Z(n, m),
              hyperbola_dir_norm2_den_deg_Z(n, m)),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_raw_f_scale_num_deg_Z(n, m),
              hyperbola_raw_f_scale_den_deg_Z(n, m),
              hyperbola_dir_norm2_num_deg_Z(n, m),
              hyperbola_dir_norm2_den_deg_Z(n, m))) &&
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_raw_f),
           rat_poly_general_num_deg_Z
             (hyperbola_raw_f_left_num_deg_Z(n, m),
              hyperbola_raw_f_tail_num_deg_Z(n, m)),
           rat_poly_general_den_deg_Z
             (hyperbola_raw_f_left_den_deg_Z(n, m),
              hyperbola_raw_f_tail_den_deg_Z(n, m)),
           rat_poly_sub_general_num_deg_Z
             (hyperbola_raw_f_left_num_deg_Z(n, m),
              hyperbola_raw_f_left_den_deg_Z(n, m),
              hyperbola_raw_f_tail_num_deg_Z(n, m),
              hyperbola_raw_f_tail_den_deg_Z(n, m))) *
        rat_poly_undef_exists_Z
          (&(ws->raw.F),
           rat_poly_sub_general_num_deg_Z
             (hyperbola_raw_f_left_num_deg_Z(n, m),
              hyperbola_raw_f_left_den_deg_Z(n, m),
              hyperbola_raw_f_tail_num_deg_Z(n, m),
              hyperbola_raw_f_tail_den_deg_Z(n, m)),
           rat_poly_sub_general_den_deg_Z
             (hyperbola_raw_f_left_num_deg_Z(n, m),
              hyperbola_raw_f_left_den_deg_Z(n, m),
              hyperbola_raw_f_tail_num_deg_Z(n, m),
              hyperbola_raw_f_tail_den_deg_Z(n, m))) *
        rat_poly_store_value_exists_Z
          (&(ws->raw_f_left),
           hyperbola_raw_f_left_num_deg_Z(n, m),
           hyperbola_raw_f_left_den_deg_Z(n, m),
           hyperbola_raw_f_left_num_Z
             (cx_num, cx_den, cy_num, cy_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_raw_f_left_den_Z
             (cx_den, cy_den, real_den, imag_den,
              dir_x_den, dir_y_den, n, m)) *
        rat_poly_store_value_exists_Z
          (&(ws->raw_f_tail),
           hyperbola_raw_f_tail_num_deg_Z(n, m),
           hyperbola_raw_f_tail_den_deg_Z(n, m),
           hyperbola_raw_f_tail_num_Z
             (real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den, n, m),
           hyperbola_raw_f_tail_den_Z
             (real_den, imag_den, dir_x_den, dir_y_den, n, m))
  */
  rat_poly_sub_general(&(ws->op_raw_f),
                       &(ws->raw.F), &(ws->raw_f_left), &(ws->raw_f_tail));
  return;
}

struct rat_conic rat_hyperbola_conic_coeffs(struct rat_hyperbola_conic_workspace *ws,
                                          struct rat_hyperbola *h,
                                          struct rat_poly *zero,
                                          struct rat_poly *two)
{
  rat_hyperbola_conic_raw(ws, h, zero, two);
  return rat_conic_normalize(&(ws->normalize_ws), &(ws->raw));
}

void rat_hyperbola_missed_point(struct rat_center_conic_missed_point_workspace *ws,
                              struct rat_hyperbola *h,
                              struct rat_poly *zero)
/*@ With n m
         cx_num cx_den cy_num cy_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den
         zero_num zero_den
    Require ws != 0 && h != 0 && zero != 0 &&
            &(h->center.x) != 0 && &(h->center.y) != 0 &&
            &(h->real_scale) != 0 && &(h->dir_x) != 0 && &(h->dir_y) != 0 &&
            &(ws->out.x) != 0 && &(ws->out.y) != 0 &&
            &(ws->real_x) != 0 && &(ws->real_y) != 0 &&
            &(ws->op_real_x) != 0 && &(ws->op_real_y) != 0 &&
            &(ws->op_out_x) != 0 && &(ws->op_out_y) != 0 &&
            rat_hyperbola_missed_point_call_ready_Z
              (cx_num, cx_den, cy_num, cy_den,
               real_num, real_den,
               dir_x_num, dir_x_den, dir_y_num, dir_y_den,
               n, m) &&
            rat_poly_store_value_exists_Z(&(h->center.x), n, m, cx_num, cx_den) *
            rat_poly_store_value_exists_Z(&(h->center.y), n, m, cy_num, cy_den) *
            rat_poly_store_value_exists_Z(&(h->real_scale), n, m, real_num, real_den) *
            rat_poly_store_value_exists_Z(&(h->imag_scale), n, m, imag_num, imag_den) *
            rat_poly_store_value_exists_Z(&(h->dir_x), n, m, dir_x_num, dir_x_den) *
            rat_poly_store_value_exists_Z(&(h->dir_y), n, m, dir_y_num, dir_y_den) *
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
    Ensure rat_hyperbola_missed_point_result_frame_Z
             (ws, h, zero,
              cx_num, cx_den, cy_num, cy_den,
              real_num, real_den, imag_num, imag_den,
              dir_x_num, dir_x_den, dir_y_num, dir_y_den,
              zero_num, zero_den, n, m)
*/
{
  rat_poly_mul_general(&(ws->op_real_x),
                       &(ws->real_x), &(h->real_scale), &(h->dir_x));
  rat_poly_mul_general(&(ws->op_real_y),
                       &(ws->real_y), &(h->real_scale), &(h->dir_y));
  rat_poly_sub_general(&(ws->op_out_x),
                       &(ws->out.x), &(h->center.x), &(ws->real_x));
  rat_poly_sub_general(&(ws->op_out_y),
                       &(ws->out.y), &(h->center.y), &(ws->real_y));
  /*@ Assert
        rat_hyperbola_missed_point_result_frame_Z
          (ws, h, zero,
           cx_num, cx_den, cy_num, cy_den,
           real_num, real_den, imag_num, imag_den,
           dir_x_num, dir_x_den, dir_y_num, dir_y_den,
           zero_num, zero_den, n, m)
  */
  return;
}


