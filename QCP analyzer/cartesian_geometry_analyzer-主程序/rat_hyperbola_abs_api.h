#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_HYPERBOLA_ABS_API_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_HYPERBOLA_ABS_API_H

#include "rat_hyperbola_def.h"
#include "rat_line_abs_api.h"

/*@ Import Coq Require Import
      SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_hyperbola_abs_lib */

/*@ Extern Coq
    (rat_hyperbola_val :: *)
    (rat_conic_val :: *)
    (rat_hyperbola_param_workspace_val :: *)
    (rat_hyperbola_missed_point_workspace_val :: *)
    (rat_hyperbola_conic_coeffs_workspace_val :: *) */

/*@ Extern Coq
    (rhv_center : rat_hyperbola_val -> rat_point_val)
    (rhv_real_scale : rat_hyperbola_val -> rat_poly_val)
    (rhv_imag_scale : rat_hyperbola_val -> rat_poly_val)
    (rhv_dir_x : rat_hyperbola_val -> rat_poly_val)
    (rhv_dir_y : rat_hyperbola_val -> rat_poly_val)
    (rhpw_t2 : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_one_plus_t2 : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_one_minus_t2 : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_two_t : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_alpha : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_beta : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_real_alpha : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_imag_beta : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_real_x : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_imag_x : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_real_y : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_imag_y : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_x_shift : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_y_shift : rat_hyperbola_param_workspace_val -> rat_poly_val)
    (rhpw_one_plus_t2_ws : rat_hyperbola_param_workspace_val -> rat_poly_workspace_val)
    (rhpw_one_minus_t2_ws : rat_hyperbola_param_workspace_val -> rat_poly_workspace_val)
    (rhpw_x_shift_ws : rat_hyperbola_param_workspace_val -> rat_poly_workspace_val)
    (rhpw_out_x_ws : rat_hyperbola_param_workspace_val -> rat_poly_workspace_val)
    (rhpw_y_shift_ws : rat_hyperbola_param_workspace_val -> rat_poly_workspace_val)
    (rhpw_out_y_ws : rat_hyperbola_param_workspace_val -> rat_poly_workspace_val)
    (rhmw_real_x : rat_hyperbola_missed_point_workspace_val -> rat_poly_val)
    (rhmw_real_y : rat_hyperbola_missed_point_workspace_val -> rat_poly_val)
    (rhmw_out_x_ws : rat_hyperbola_missed_point_workspace_val -> rat_poly_workspace_val)
    (rhmw_out_y_ws : rat_hyperbola_missed_point_workspace_val -> rat_poly_workspace_val)
    (recv_A : rat_conic_val -> rat_poly_val)
    (recv_B : rat_conic_val -> rat_poly_val)
    (recv_C : rat_conic_val -> rat_poly_val)
    (recv_D : rat_conic_val -> rat_poly_val)
    (recv_E : rat_conic_val -> rat_poly_val)
    (recv_F : rat_conic_val -> rat_poly_val) */

/*@ Extern Coq
    (rat_hyperbola_store_Z : Z -> rat_hyperbola_val -> Assertion)
    (rat_conic_store_Z : Z -> rat_conic_val -> Assertion)

    (rat_hyperbola_from_coeffs_output_Z :
       Z -> rat_hyperbola_val ->
       rat_point_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val ->
       Assertion)
    (rat_hyperbola_from_coeffs_val_Z :
       rat_point_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val ->
       rat_hyperbola_val)
    (rat_hyperbola_from_coeffs_spec_Z :
       rat_point_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val ->
       rat_hyperbola_val -> Prop)

    (rat_hyperbola_param_point_guard_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_t2_block_ready_Z :
       rat_poly_val -> Prop)
    (rat_hyperbola_param_basis_block_ready_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_ab_block_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_ab_alpha_div_ready_Z :
       rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_ab_beta_div_ready_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_ab_real_alpha_mul_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_ab_imag_beta_mul_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_x_block_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_x_real_x_mul_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_x_imag_x_mul_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_x_shift_sub_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_x_out_x_add_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_y_block_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_y_real_y_mul_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_y_imag_y_mul_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_y_shift_add_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_y_out_y_add_ready_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_hyperbola_param_point_output_Z :
       Z -> rat_point_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_point_workspace_Z :
       Z -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_point_workspace_store_Z :
       Z -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_t2_val_Z :
       rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_one_plus_t2_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_one_minus_t2_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_two_t_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_alpha_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_beta_val_Z :
       rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_real_alpha_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_imag_beta_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_real_x_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_imag_x_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_x_shift_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_real_y_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_imag_y_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_y_shift_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_poly_val)
    (rat_hyperbola_param_basis_block_input_Z :
       Z -> rat_hyperbola_param_workspace_val ->
       rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_basis_block_output_Z :
       Z -> rat_hyperbola_param_workspace_val ->
       rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_ab_block_input_Z :
       Z -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_ab_block_output_Z :
       Z -> rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_x_block_input_Z :
       Z -> Z -> rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_x_block_output_Z :
       Z -> Z -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_x_output_Z :
       Z -> rat_point_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_y_block_input_Z :
       Z -> Z -> rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_y_output_Z :
       Z -> rat_point_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_t2_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_basis_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_ab_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_ab_alpha_div_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_ab_beta_div_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_ab_real_alpha_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_ab_imag_beta_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_x_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_x_real_x_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_x_imag_x_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_x_shift_sub_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_x_out_x_add_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_y_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_y_real_y_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_y_imag_y_mul_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_y_shift_add_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_y_out_y_add_call_frame_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_param_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_param_point_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_point_val)
    (rat_hyperbola_param_point_spec_R :
       rat_hyperbola_val -> rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_point_val ->
       Prop)

    (rat_hyperbola_missed_point_guard_Z :
       rat_hyperbola_val -> Prop)
    (rat_hyperbola_missed_real_block_ready_Z :
       rat_hyperbola_val -> Prop)
    (rat_hyperbola_missed_real_x_mul_ready_Z :
       rat_hyperbola_val -> Prop)
    (rat_hyperbola_missed_real_y_mul_ready_Z :
       rat_hyperbola_val -> Prop)
    (rat_hyperbola_missed_out_block_ready_Z :
       rat_hyperbola_val -> Prop)
    (rat_hyperbola_missed_out_x_sub_ready_Z :
       rat_hyperbola_val -> Prop)
    (rat_hyperbola_missed_out_y_sub_ready_Z :
       rat_hyperbola_val -> Prop)
    (rat_hyperbola_missed_point_output_Z :
       Z -> rat_point_val -> rat_hyperbola_val -> Assertion)
    (rat_hyperbola_missed_point_workspace_Z :
       Z -> rat_hyperbola_missed_point_workspace_val -> rat_hyperbola_val -> Assertion)
    (rat_hyperbola_missed_point_workspace_store_Z :
       Z -> rat_hyperbola_missed_point_workspace_val -> rat_hyperbola_val -> Assertion)
    (rat_hyperbola_missed_out_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_missed_point_workspace_val ->
       rat_hyperbola_val -> Assertion)
    (rat_hyperbola_missed_real_x_mul_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_missed_point_workspace_val ->
       rat_hyperbola_val -> Assertion)
    (rat_hyperbola_missed_real_y_mul_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_missed_point_workspace_val ->
       rat_hyperbola_val -> Assertion)
    (rat_hyperbola_missed_out_x_sub_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_missed_point_workspace_val ->
       rat_hyperbola_val -> Assertion)
    (rat_hyperbola_missed_out_y_sub_call_frame_Z :
       Z -> Z -> Z ->
       rat_point_val -> rat_hyperbola_missed_point_workspace_val ->
       rat_hyperbola_val -> Assertion)
    (rat_hyperbola_missed_real_x_val_Z :
       rat_hyperbola_val -> rat_poly_val)
    (rat_hyperbola_missed_real_y_val_Z :
       rat_hyperbola_val -> rat_poly_val)
    (rat_hyperbola_missed_out_x_val_Z :
       rat_hyperbola_val -> rat_poly_val)
    (rat_hyperbola_missed_out_y_val_Z :
       rat_hyperbola_val -> rat_poly_val)
    (rat_hyperbola_missed_point_val_Z :
       rat_hyperbola_val -> rat_point_val)
    (rat_hyperbola_missed_point_spec_R :
       rat_hyperbola_val -> rat_point_val -> Prop)

    (rat_hyperbola_conic_coeffs_guard_Z :
       rat_hyperbola_val -> rat_poly_val -> Prop)
    (rat_hyperbola_conic_coeffs_output_Z :
       Z -> rat_conic_val -> rat_hyperbola_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_conic_coeffs_workspace_Z :
       Z -> rat_hyperbola_conic_coeffs_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_conic_coeffs_workspace_store_Z :
       Z -> rat_hyperbola_conic_coeffs_workspace_val ->
       rat_hyperbola_val -> rat_poly_val -> Assertion)
    (rat_hyperbola_conic_coeffs_val_Z :
       rat_hyperbola_val -> rat_poly_val -> rat_conic_val)
    (rat_hyperbola_conic_coeffs_spec_R :
       rat_hyperbola_val -> rat_poly_val -> rat_conic_val -> Prop) */

#endif
