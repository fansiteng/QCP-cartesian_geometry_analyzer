#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_ELLIPSE_API_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_ELLIPSE_API_H

#include "rat_ellipse_def.h"
#include "rat_line_api.h"

/*@ Import Coq Require Import
      SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_ellipse_abs_lib */

/*@ Extern Coq
    (rat_ellipse_val :: *)
    (rat_conic_val :: *)
    (rat_ellipse_param_workspace_val :: *)
    (rat_ellipse_missed_point_workspace_val :: *)
    (rat_ellipse_conic_coeffs_workspace_val :: *) */

/*@ Extern Coq
    (reav_center : rat_ellipse_val -> rat_point_val)
    (reav_real_scale : rat_ellipse_val -> rat_poly_val)
    (reav_imag_scale : rat_ellipse_val -> rat_poly_val)
    (reav_dir_x : rat_ellipse_val -> rat_poly_val)
    (reav_dir_y : rat_ellipse_val -> rat_poly_val)
    (repw_t2 : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_one_plus_t2 : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_one_minus_t2 : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_two_t : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_alpha : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_beta : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_real_alpha : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_imag_beta : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_real_x : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_imag_x : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_real_y : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_imag_y : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_x_shift : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_y_shift : rat_ellipse_param_workspace_val -> rat_poly_val)
    (repw_one_plus_t2_ws : rat_ellipse_param_workspace_val -> rat_poly_workspace_val)
    (repw_one_minus_t2_ws : rat_ellipse_param_workspace_val -> rat_poly_workspace_val)
    (repw_x_shift_ws : rat_ellipse_param_workspace_val -> rat_poly_workspace_val)
    (repw_out_x_ws : rat_ellipse_param_workspace_val -> rat_poly_workspace_val)
    (repw_y_shift_ws : rat_ellipse_param_workspace_val -> rat_poly_workspace_val)
    (repw_out_y_ws : rat_ellipse_param_workspace_val -> rat_poly_workspace_val)
    (remw_real_x : rat_ellipse_missed_point_workspace_val -> rat_poly_val)
    (remw_real_y : rat_ellipse_missed_point_workspace_val -> rat_poly_val)
    (remw_out_x_ws : rat_ellipse_missed_point_workspace_val -> rat_poly_workspace_val)
    (remw_out_y_ws : rat_ellipse_missed_point_workspace_val -> rat_poly_workspace_val)
    (recv_A : rat_conic_val -> rat_poly_val)
    (recv_B : rat_conic_val -> rat_poly_val)
    (recv_C : rat_conic_val -> rat_poly_val)
    (recv_D : rat_conic_val -> rat_poly_val)
    (recv_E : rat_conic_val -> rat_poly_val)
    (recv_F : rat_conic_val -> rat_poly_val)
    (recw_real2 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_imag2 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_dir_x2 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_dir_y2 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_dir_xy : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_dir_norm : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_dir_norm2 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_center_dot_x : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_center_dot_y : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_center_dot : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_neg_center_dot : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_center_cross_x : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_center_cross_y : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_center_cross : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_dir_norm_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_center_dot_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_center_cross_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_raw_a_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_raw_b_base_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_raw_c_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_raw_d_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_raw_e_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_raw_f_left_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_raw_f_ws : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_workspace_val)
    (recw_neg_center_dot2 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_center_cross2 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_tmp1 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_tmp2 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_tmp3 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_tmp4 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_c_left : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_c_right : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_d_left_seed : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_d_left_core : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_d_left : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_d_right_seed : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_d_right_core : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_e_left_seed : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_e_left_core : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_e_left : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_e_right_seed : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_e_right_core : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_f_left1 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_f_left2 : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_f_left : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_f_scale : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val)
    (recw_raw_f_tail : rat_ellipse_conic_coeffs_workspace_val -> rat_poly_val) */

/*@ Extern Coq
    (rat_ellipse_store_Z : Z -> rat_ellipse_val -> Assertion)
    (rat_ellipse_store_undef_Z : Z -> Assertion)
    (rat_conic_store_Z : Z -> rat_conic_val -> Assertion)
    (rat_conic_store_undef_Z : Z -> Assertion)
    (rat_ellipse_raw_a_done_Z :
       Z -> rat_ellipse_val -> Assertion)

    (rat_ellipse_from_coeffs_output_Z :
       Z -> rat_ellipse_val ->
       rat_point_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val ->
       Assertion)
    (rat_ellipse_from_coeffs_val_Z :
       rat_point_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val ->
       rat_ellipse_val)
    (rat_ellipse_from_coeffs_spec_Z :
       rat_point_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val ->
       rat_ellipse_val -> Prop)

    (rat_ellipse_param_point_guard_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_t2_block_ready_Z :
       rat_poly_val -> Prop)
    (rat_ellipse_param_basis_block_ready_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_ab_block_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_ab_alpha_div_ready_Z :
       rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_ab_beta_div_ready_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_ab_real_alpha_mul_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_ab_imag_beta_mul_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_x_block_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_x_real_x_mul_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_x_imag_x_mul_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_x_shift_sub_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_x_out_x_add_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_y_block_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_y_real_y_mul_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_y_imag_y_mul_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_y_shift_add_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_y_out_y_add_ready_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_ellipse_param_point_output_Z :
       Z -> rat_point_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_point_result_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_val ->
       rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_workspace_undef_Z :
       Z -> Assertion)
    (rat_ellipse_param_workspace_store_Z :
       Z -> rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_point_workspace_Z :
       Z -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_point_workspace_store_Z :
       Z -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_t2_val_Z :
       rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_one_plus_t2_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_one_minus_t2_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_two_t_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_alpha_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_beta_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_real_alpha_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_imag_beta_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_real_x_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_imag_x_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_x_shift_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_real_y_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_imag_y_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_y_shift_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_param_basis_block_input_Z :
       Z -> rat_ellipse_param_workspace_val ->
       rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_basis_block_output_Z :
       Z -> rat_ellipse_param_workspace_val ->
       rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_ab_block_input_Z :
       Z -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_ab_block_output_Z :
       Z -> rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_x_block_input_Z :
       Z -> Z -> rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_x_block_output_Z :
       Z -> Z -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_x_output_Z :
       Z -> rat_point_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_y_block_input_Z :
       Z -> Z -> rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_y_output_Z :
       Z -> rat_point_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_t2_block_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_basis_block_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_ab_block_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_x_block_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_y_block_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_t2_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_basis_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_ab_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_ab_alpha_div_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_ab_beta_div_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_ab_real_alpha_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_ab_imag_beta_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_x_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_x_real_x_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_x_imag_x_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_x_shift_sub_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_x_out_x_add_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_y_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_y_real_y_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_y_imag_y_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_y_shift_add_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_y_out_y_add_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_param_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_ellipse_param_point_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_point_val)
    (rat_ellipse_param_point_spec_R :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_point_val ->
       Prop)

    (rat_ellipse_missed_point_guard_Z :
       rat_ellipse_val -> Prop)
    (rat_ellipse_missed_real_block_ready_Z :
       rat_ellipse_val -> Prop)
    (rat_ellipse_missed_real_x_mul_ready_Z :
       rat_ellipse_val -> Prop)
    (rat_ellipse_missed_real_y_mul_ready_Z :
       rat_ellipse_val -> Prop)
    (rat_ellipse_missed_out_block_ready_Z :
       rat_ellipse_val -> Prop)
    (rat_ellipse_missed_out_x_sub_ready_Z :
       rat_ellipse_val -> Prop)
    (rat_ellipse_missed_out_y_sub_ready_Z :
       rat_ellipse_val -> Prop)
    (rat_ellipse_missed_point_output_Z :
       Z -> rat_point_val -> rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_workspace_undef_Z :
       Z -> Assertion)
    (rat_ellipse_missed_workspace_store_Z :
       Z -> rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_point_workspace_Z :
       Z -> rat_ellipse_missed_point_workspace_val -> rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_point_workspace_store_Z :
       Z -> rat_ellipse_missed_point_workspace_val -> rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_out_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_missed_point_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_real_x_mul_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_missed_point_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_real_x_block_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_missed_point_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_real_y_mul_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_missed_point_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_real_y_block_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_missed_point_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_out_x_sub_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_missed_point_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_out_x_block_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_missed_point_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_out_y_sub_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_missed_point_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_out_y_block_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_ellipse_missed_point_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_missed_real_x_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_missed_real_y_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_missed_out_x_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_missed_out_y_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_missed_point_val_Z :
       rat_ellipse_val -> rat_point_val)
    (rat_ellipse_missed_point_spec_R :
       rat_ellipse_val -> rat_point_val -> Prop)

    (rat_ellipse_conic_coeffs_guard_Z :
       rat_ellipse_val -> rat_poly_val -> Prop)
    (rat_ellipse_conic_coeffs_output_Z :
       Z -> rat_conic_val -> rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_workspace_undef_Z :
       Z -> Assertion)
    (rat_ellipse_conic_workspace_store_Z :
       Z -> rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_coeffs_result_Z :
       Z -> Z -> Z -> Z ->
       rat_ellipse_val -> rat_poly_val -> rat_conic_val -> Assertion)
    (rat_ellipse_conic_coeffs_workspace_Z :
       Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_coeffs_workspace_store_Z :
       Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_real2_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_imag2_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_dir_x2_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_dir_y2_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_dir_xy_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_dir_norm_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_dir_norm2_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_center_dot_x_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_center_dot_y_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_center_dot_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_neg_center_dot_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_center_cross_x_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_center_cross_y_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_center_cross_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_center_cross2_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_neg_center_dot2_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_a_left_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_a_right_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_A_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_b_base_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_b_scaled_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_B_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_raw_c_left_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_c_right_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_C_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_d_left_seed_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_d_left_core_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_d_right_seed_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_d_right_core_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_d_left_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_D_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_raw_e_left_seed_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_e_left_core_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_e_right_seed_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_e_right_core_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_e_left_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_E_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_poly_val)
    (rat_ellipse_raw_f_left1_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_f_left2_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_f_left_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_f_scale_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_raw_f_tail_val_Z :
       rat_ellipse_val -> rat_poly_val)
    (rat_ellipse_conic_coeffs_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_conic_val)
    (rat_ellipse_conic_output_from_b_Z :
       Z -> rat_conic_val -> rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_output_from_c_Z :
       Z -> rat_conic_val -> rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_output_from_d_Z :
       Z -> rat_conic_val -> rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_output_from_e_Z :
       Z -> rat_conic_val -> rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_output_from_f_Z :
       Z -> rat_conic_val -> rat_ellipse_val -> Assertion)
    (rat_ellipse_conic_pre_block_input_Z :
       Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_conic_pre_block_output_Z :
       Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_conic_a_block_input_Z :
       Z -> Z -> rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_a_block_output_Z :
       Z -> Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> Assertion)
    (rat_ellipse_conic_b_block_input_Z :
       Z -> Z -> rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_b_block_output_Z :
       Z -> Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_c_block_input_Z :
       Z -> Z -> rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_c_block_output_Z :
       Z -> Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_d_block_input_Z :
       Z -> Z -> rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_d_block_output_Z :
       Z -> Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_e_block_input_Z :
       Z -> Z -> rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_e_block_output_Z :
       Z -> Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_block_input_Z :
       Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_prefix_output_Z :
       Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_basis_input_Z :
       Z -> rat_ellipse_val -> Assertion)
    (rat_ellipse_conic_f_after_neg2_basis_Z :
       Z -> rat_ellipse_val -> Assertion)
    (rat_ellipse_conic_f_block_output_Z :
       Z -> Z -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_pre_block_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_a_block_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_b_block_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_c_block_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_d_block_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_d_left_seed_mul_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_d_after_left_seed_tail_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_d_after_left_core_tail_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_d_left_core_mul_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_after_neg2_output_Z :
       Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_basis_block_output_Z :
       Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_after_left1_output_Z :
       Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_after_left2_output_Z :
       Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_left_chain_output_Z :
       Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_after_scale_output_Z :
       Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_tail_chain_output_Z :
       Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_neg2_square_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_cross2_square_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_left1_mul_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_left2_mul_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_left_add_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_scale_mul_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_tail_mul_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_sub_call_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_e_block_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_f_block_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_result_frame_Z :
       Z -> Z -> Z -> Z ->
       rat_ellipse_conic_coeffs_workspace_val ->
       rat_ellipse_val -> rat_poly_val -> Assertion)
    (rat_ellipse_conic_coeffs_val_Z :
       rat_ellipse_val -> rat_poly_val -> rat_conic_val)
    (rat_ellipse_conic_coeffs_spec_R :
       rat_ellipse_val -> rat_poly_val -> rat_conic_val -> Prop) */

void rat_ellipse_from_coeffs(struct rat_ellipse *out,
                             struct rat_point *center,
                             struct rat_poly *real_scale,
                             struct rat_poly *imag_scale,
                             struct rat_poly *dir_x,
                             struct rat_poly *dir_y)
/*@ With cv rv iv dxv dyv oldv
    Require rat_point_store_Z(center, cv) *
            rat_poly_store_Z(real_scale, rv) *
            rat_poly_store_Z(imag_scale, iv) *
            rat_poly_store_Z(dir_x, dxv) *
            rat_poly_store_Z(dir_y, dyv) *
            rat_ellipse_from_coeffs_output_Z(out, oldv, cv, rv, iv, dxv, dyv)
    Ensure rat_ellipse_from_coeffs_spec_Z(
             cv, rv, iv, dxv, dyv,
             rat_ellipse_from_coeffs_val_Z(cv, rv, iv, dxv, dyv)) &&
           rat_point_store_Z(center, cv) *
           rat_poly_store_Z(real_scale, rv) *
           rat_poly_store_Z(imag_scale, iv) *
           rat_poly_store_Z(dir_x, dxv) *
           rat_poly_store_Z(dir_y, dyv) *
           rat_ellipse_store_Z(out, rat_ellipse_from_coeffs_val_Z(cv, rv, iv, dxv, dyv))
*/
;

void rat_ellipse_param_point(struct rat_ellipse_param_workspace *ws,
                             struct rat_point *out,
                             struct rat_ellipse *e,
                             struct rat_poly *t,
                             struct rat_poly *one,
                             struct rat_poly *two)
/*@ With ev tv onev twov oldv oldw
    Require rat_ellipse_param_point_guard_Z(ev, tv, onev, twov) &&
            rat_ellipse_store_Z(e, ev) *
            rat_poly_store_Z(t, tv) *
            rat_poly_store_Z(one, onev) *
            rat_poly_store_Z(two, twov) *
            rat_ellipse_param_point_output_Z(out, oldv, ev, tv, onev, twov) *
            rat_ellipse_param_point_workspace_Z(ws, oldw, ev, tv, onev, twov)
    Ensure rat_ellipse_param_point_spec_R(
             ev, tv, onev, twov,
             rat_ellipse_param_point_val_Z(ev, tv, onev, twov)) &&
           rat_ellipse_store_Z(e, ev) *
           rat_poly_store_Z(t, tv) *
           rat_poly_store_Z(one, onev) *
           rat_poly_store_Z(two, twov) *
           rat_point_store_Z(out, rat_ellipse_param_point_val_Z(ev, tv, onev, twov)) *
           rat_ellipse_param_point_workspace_store_Z(ws, oldw, ev, tv, onev, twov)
*/
;

void rat_ellipse_missed_point(struct rat_ellipse_missed_point_workspace *ws,
                              struct rat_point *out,
                              struct rat_ellipse *e)
/*@ With ev oldv oldw
    Require rat_ellipse_missed_point_guard_Z(ev) &&
            rat_ellipse_store_Z(e, ev) *
            rat_ellipse_missed_point_output_Z(out, oldv, ev) *
            rat_ellipse_missed_point_workspace_Z(ws, oldw, ev)
    Ensure rat_ellipse_missed_point_spec_R(
             ev, rat_ellipse_missed_point_val_Z(ev)) &&
           rat_ellipse_store_Z(e, ev) *
           rat_point_store_Z(out, rat_ellipse_missed_point_val_Z(ev)) *
           rat_ellipse_missed_point_workspace_store_Z(ws, oldw, ev)
*/
;

void rat_ellipse_conic_coeffs(struct rat_ellipse_conic_coeffs_workspace *ws,
                              struct rat_conic *out,
                              struct rat_ellipse *e,
                              struct rat_poly *two)
/*@ With ev twov oldv oldw
    Require rat_ellipse_conic_coeffs_guard_Z(ev, twov) &&
            rat_ellipse_store_Z(e, ev) *
            rat_poly_store_Z(two, twov) *
            rat_ellipse_conic_coeffs_output_Z(out, oldv, ev, twov) *
            rat_ellipse_conic_coeffs_workspace_Z(ws, oldw, ev, twov)
    Ensure rat_ellipse_conic_coeffs_spec_R(
             ev, twov, rat_ellipse_conic_coeffs_val_Z(ev, twov)) &&
           rat_ellipse_store_Z(e, ev) *
           rat_poly_store_Z(two, twov) *
           rat_conic_store_Z(out, rat_ellipse_conic_coeffs_val_Z(ev, twov)) *
           rat_ellipse_conic_coeffs_workspace_store_Z(ws, oldw, ev, twov)
*/
;

#endif
