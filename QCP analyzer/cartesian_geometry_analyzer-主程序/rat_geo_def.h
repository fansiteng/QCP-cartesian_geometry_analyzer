/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib */
/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.angle_frame_lib */
/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_intersection_frame_lib */
/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_frame_lib */
/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.ellipse_frame_lib */
/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.hyperbola_frame_lib_rebuild_from_ellipse */
/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_geo_record_lib */

/*@ Extern Coq (rat_frac_val :: *) */
/*@ Extern Coq (rat_point_val :: *) */
/*@ Extern Coq (rat_conic_val :: *) */
/*@ Extern Coq (rat_ellipse_val :: *) */
/*@ Extern Coq (rfv_num : rat_frac_val -> list Z)
               (rfv_den : rat_frac_val -> list Z)
               (rfv_num_deg : rat_frac_val -> Z)
               (rfv_den_deg : rat_frac_val -> Z) */
/*@ Extern Coq (rat_frac_add_call_frame_fields_Z :
                  Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_frac_mul_call_frame_fields_Z :
                  Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rev_center_x : rat_ellipse_val -> rat_frac_val)
               (rev_center_y : rat_ellipse_val -> rat_frac_val)
               (rev_real_scale : rat_ellipse_val -> rat_frac_val)
               (rev_imag_scale : rat_ellipse_val -> rat_frac_val)
               (rev_dir_x : rat_ellipse_val -> rat_frac_val)
               (rev_dir_y : rat_ellipse_val -> rat_frac_val) */
/*@ Extern Coq (rat_ellipse_param_point_val :
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> rat_point_val)
               (rat_ellipse_param_point_spec_val_R :
                  rat_point_val -> rat_ellipse_val -> rat_frac_val ->
                  rat_frac_val -> rat_frac_val -> Z -> Z -> Prop)
               (rat_ellipse_param_constants_spec_val_R :
                  rat_frac_val -> rat_frac_val -> Prop)
               (rat_ellipse_param_call_ready_val_Z :
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Prop)
               (rat_ellipse_missed_point_val :
                  rat_ellipse_val -> Z -> Z -> rat_point_val)
               (rat_ellipse_missed_point_spec_val_R :
                  rat_point_val -> rat_ellipse_val -> Prop)
               (rat_ellipse_missed_point_call_ready_val_Z :
                  rat_ellipse_val -> Z -> Z -> Prop)
               (rat_ellipse_missed_point_call_frame_val_Z :
                  Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                  Z -> Z -> Assertion)
               (rat_ellipse_missed_point_result_frame_val_Z :
                  Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                  Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_spec_val_R :
                   rat_ellipse_val -> rat_conic_val -> Prop)
                (rat_ellipse_conic_raw_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z ->
                   rat_conic_val) */
/*@ Extern Coq (rat_ellipse_conic_raw_initial_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_pre_resources_val_Z :
                   Z -> rat_ellipse_val -> rat_frac_val -> Z -> Z ->
                   Assertion)
                (rat_ellipse_conic_raw_result_frame_val_Z :
                   Z -> rat_ellipse_val -> rat_frac_val -> Z -> Z ->
                   Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_core_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop)
                (rat_poly_two_spec_val_R : rat_frac_val -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_input_store_val_Z :
                  Z -> Z -> rat_ellipse_val -> rat_frac_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_square_ready_val_Z :
                  rat_ellipse_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_square_workspace_val_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_dirxy_ready_val_Z :
                  rat_ellipse_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_dirxy_workspace_val_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_dir_norm_add_ready_val_Z :
                  rat_ellipse_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_dir_norm_add_workspace_val_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_dir_norm_square_ready_val_Z :
                  rat_ellipse_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_dir_norm_square_workspace_val_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_center_dot_ready_val_Z :
                  rat_ellipse_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_center_dot_workspace_val_Z :
                  Z -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_center_cross_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop)
                (rat_ellipse_conic_raw_center_cross_workspace_val_Z :
                   Z -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_after_center_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_after_a_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
                 (rat_ellipse_conic_raw_after_b_sub_frame_val_Z :
                    Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                    Z -> Z -> Assertion)
                 (rat_ellipse_conic_raw_after_b_mul_frame_val_Z :
                    Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                    Z -> Z -> Assertion)
                 (rat_ellipse_conic_raw_b_done_val_Z :
                    Z -> rat_ellipse_val -> rat_frac_val ->
                    Z -> Z -> Assertion)
                 (rat_ellipse_conic_raw_after_b_two_frame_val_Z :
                    Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                    Z -> Z -> Assertion)
                  (rat_ellipse_conic_raw_center_square_ready_val_Z :
                     rat_ellipse_val -> Z -> Z -> Prop)
                (rat_ellipse_conic_raw_center_square_workspace_val_Z :
                   Z -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_neg_center_square_frame_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_after_neg_center_square_frame_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_center_cross_square_frame_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_a1_ready_val_Z :
                  rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_a1_tmp_val_Z :
                  Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_a_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_a_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_b_sub_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_b_sub_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_b_mul_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_b_mul_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_b_two_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_b_two_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_left_seed_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_left_seed_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_d_left_seed_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (rat_ellipse_conic_raw_d_left_core_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop)
               (ellipse_d_left_core_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (rat_ellipse_conic_raw_after_d_left_seed_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_right_seed_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_right_seed_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_left_core_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_left_two_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_after_d_left_core_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_left_two_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_left_two_workspace_record_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_d_left_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> rat_frac_val)
               (rat_ellipse_conic_raw_after_d_left_two_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_d_right_seed_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (rat_ellipse_conic_raw_d_right_core_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_after_d_right_seed_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_right_core_workspace_record_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_d_right_core_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (ellipse_d_core_sub_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (rat_ellipse_conic_raw_d_right_two_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_after_d_right_core_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_right_two_workspace_record_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_d_right_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> rat_frac_val)
               (ellipse_raw_d_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> rat_frac_val)
               (rat_ellipse_conic_raw_after_d_left_core_for_right_seed_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_after_d_right_core_for_core_sub_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_after_d_right_seed_for_core_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_core_sub_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_after_d_core_sub_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_two_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_d_core_sub_workspace_val_Z :
                   Z -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_two_workspace_val_Z :
                   Z -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_after_d_done_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_sub_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_after_d_right_two_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_sub_terms_frame_val_Z :
                   Z -> rat_ellipse_val -> rat_frac_val -> Z -> Z ->
                   Assertion)
               (rat_ellipse_conic_raw_d_sub_workspace_exact_val_Z :
                   Z -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_d_sub_workspace_record_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_d_left_term_num_deg_Z : Z -> Z -> Z)
               (ellipse_d_left_term_den_deg_Z : Z -> Z -> Z)
               (ellipse_d_right_core_record_num_deg_Z : Z -> Z -> Z)
               (ellipse_d_right_core_record_den_deg_Z : Z -> Z -> Z)
               (ellipse_d_right_term_num_deg_Z : Z -> Z -> Z)
               (ellipse_d_right_term_den_deg_Z : Z -> Z -> Z)
               (ellipse_d_core_sub_num_deg_Z : Z -> Z -> Z)
               (ellipse_d_core_sub_den_deg_Z : Z -> Z -> Z)
               (ellipse_raw_d_record_num_deg_Z : Z -> Z -> Z)
               (ellipse_raw_d_record_den_deg_Z : Z -> Z -> Z) */
/*@ Extern Coq (ellipse_e_left_core_record_num_deg_Z : Z -> Z -> Z)
               (ellipse_e_left_core_record_den_deg_Z : Z -> Z -> Z)
               (ellipse_e_right_core_record_num_deg_Z : Z -> Z -> Z)
               (ellipse_e_right_core_record_den_deg_Z : Z -> Z -> Z)
               (ellipse_e_core_sum_record_num_deg_Z : Z -> Z -> Z)
               (ellipse_e_core_sum_record_den_deg_Z : Z -> Z -> Z)
               (ellipse_raw_e_record_num_deg_Z : Z -> Z -> Z)
               (ellipse_raw_e_record_den_deg_Z : Z -> Z -> Z) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_right_core_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_d_right_two_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_c_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_c_left_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (ellipse_c_right_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (ellipse_raw_c_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (rat_ellipse_conic_raw_after_c_done_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_seed_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_seed_workspace_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_left_seed_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_core_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_core_workspace_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_left_core_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_left_core_for_right_seed_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_two_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_two_workspace_val_Z :
                   Z -> rat_ellipse_val -> rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_left_two_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_seed_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_seed_workspace_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_right_seed_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_right_seed_for_core_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_core_ready_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_core_workspace_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_right_core_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_right_core_for_core_add_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_two_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_two_workspace_val_Z :
                   Z -> rat_ellipse_val -> rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_right_two_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_add_ready_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_add_workspace_val_Z :
                   Z -> rat_ellipse_val -> rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_core_add_ready_val_Z :
                    rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_core_add_workspace_val_Z :
                    Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_two_ready_val_Z :
                    rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_two_workspace_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_core_add_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_done_frame_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_seed_ready_record_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_seed_workspace_record_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_left_seed_frame_record_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_core_ready_record_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_left_core_workspace_record_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_seed_ready_record_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_seed_workspace_record_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_left_core_for_right_seed_frame_record_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_core_ready_record_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_right_core_workspace_record_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_right_seed_for_core_frame_record_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_core_add_ready_record_val_Z :
                   rat_ellipse_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_core_add_workspace_record_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_right_core_for_core_add_frame_record_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_two_ready_record_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_conic_raw_e_two_workspace_record_val_Z :
                   Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_core_add_frame_record_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_after_e_done_frame_record_val_Z :
                   Z -> Z -> Z -> rat_ellipse_val -> rat_frac_val ->
                   Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_e_left_seed_val_Z :
                  rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (ellipse_e_left_core_val_Z :
                  rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (ellipse_e_left_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> rat_frac_val)
               (ellipse_e_right_seed_val_Z :
                  rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (ellipse_e_right_core_val_Z :
                  rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (ellipse_e_right_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> rat_frac_val)
               (ellipse_e_core_sum_val_Z :
                  rat_ellipse_val -> Z -> Z -> rat_frac_val)
               (ellipse_raw_e_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> rat_frac_val) */
/*@ Extern Coq (rat_ellipse_neg_center_dot_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
                (rat_ellipse_center_cross_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val) */
/*@ Extern Coq (rat_ellipse_center_dot_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
                (rat_ellipse_dir_norm_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
                (rat_ellipse_dir_norm2_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val) */
/*@ Extern Coq (ellipse_raw_a_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
                (ellipse_raw_b_base_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
                (ellipse_raw_b_core_val_Z :
                   rat_ellipse_val -> Z -> Z -> rat_frac_val)
                (ellipse_raw_b_val_Z :
                   rat_ellipse_val -> rat_frac_val -> Z -> Z ->
                   rat_frac_val) */
/*@ Extern Coq (ellipse_raw_e_seed_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_seed_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_core_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_core_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_term_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_term_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_right_core_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_right_core_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_core_sum_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_core_sum_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_left_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_left_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_left_num_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> list Z)
               (ellipse_raw_e_left_den_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> list Z)
               (ellipse_raw_e_right_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_right_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_right_num_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> list Z)
               (ellipse_raw_e_right_den_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> list Z)
               (ellipse_raw_e_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_raw_e_num_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> list Z)
                (ellipse_raw_e_den_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> list Z) */
/*@ Extern Coq (ellipse_imag2_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_imag2_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_real2_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
                (ellipse_real2_den_val_Z :
                   rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_dir_x_num_val_Z :
                  rat_ellipse_val -> list Z)
               (ellipse_dir_x_den_val_Z :
                  rat_ellipse_val -> list Z)
               (ellipse_dir_y_num_val_Z :
                  rat_ellipse_val -> list Z)
               (ellipse_dir_y_den_val_Z :
                  rat_ellipse_val -> list Z)
                (ellipse_neg_center_dot2_num_val_Z :
                   rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_neg_center_dot2_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_center_cross2_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_center_cross2_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_dir_norm2_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_dir_norm2_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z) */
/*@ Extern Coq (rat_ellipse_conic_raw_f_ready_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_f_ready_legacy_disabled_val_Z :
                  rat_ellipse_val -> rat_frac_val -> Z -> Z -> Prop)
               (rat_ellipse_conic_raw_f_workspace_val_Z :
                  Z -> rat_ellipse_val -> rat_frac_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_f_workspace_legacy_disabled_val_Z :
                  Z -> rat_ellipse_val -> rat_frac_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_f_left1_workspace_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_f_left2_workspace_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_f_left_add_workspace_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_f_scale_workspace_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_f_tail_workspace_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_f_final_workspace_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_f_left1_call_frame_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_f_left1_direct_frame_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_f_left2_direct_frame_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_f_left_add_direct_frame_val_Z :
                   Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_f_left_add_call_frame_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_conic_raw_f_scale_call_frame_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_f_tail_call_frame_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion)
               (rat_ellipse_conic_raw_f_final_call_frame_val_Z :
                  Z -> rat_ellipse_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (mid_mid_mul_call_frame_Z :
                  Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (mid_mid_add_call_frame_Z :
                  Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (mid_mid_sub_call_frame_Z :
                  Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_raw_f_left1_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_left1_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_left2_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_left2_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_left_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_left_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_scale_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_scale_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_tail_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_tail_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_num_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z)
               (ellipse_raw_f_den_val_Z :
                  rat_ellipse_val -> Z -> Z -> list Z) */
/*@ Extern Coq (rat_ellipse_param_after_t2_frame_val_Z :
                   Z -> Z -> Z -> Z -> Z ->
                   rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                   rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_param_after_t2_ready_val_Z :
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_param_after_t2_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> Prop) */
/*@ Extern Coq (rat_ellipse_param_after_addsub_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_param_after_div_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_param_after_realimag_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_param_after_xmul_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_param_after_xshift_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_param_after_outx_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_param_after_ymul_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (rat_ellipse_param_after_yshift_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion) */
/*@ Extern Coq (ellipse_param_real_y_num_val_Z :
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  Z -> Z -> list Z)
               (ellipse_param_real_y_den_val_Z :
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  Z -> Z -> list Z)
               (ellipse_param_real_y_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_param_real_y_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_param_imag_y_num_val_Z :
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> list Z)
               (ellipse_param_imag_y_den_val_Z :
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> list Z)
               (ellipse_param_imag_y_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_param_imag_y_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_param_y_shift_num_val_Z :
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> list Z)
               (ellipse_param_y_shift_den_val_Z :
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> list Z)
               (ellipse_param_y_shift_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_param_y_shift_den_deg_val_Z : Z -> Z -> Z)
               (ellipse_param_out_y_num_deg_val_Z : Z -> Z -> Z)
               (ellipse_param_out_y_den_deg_val_Z : Z -> Z -> Z)
*/

/*@ Extern Coq (rat_ellipse_param_workspace_undef_Z : Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_call_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion)
               (rat_ellipse_param_call_frame_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_ellipse_param_workspace_result_Z :
                  Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_ellipse_param_after_t2_workspace_Z :
                  Z -> list Z -> list Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_after_addsub_workspace_Z :
                  Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_after_mul_two_t_tail_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_y_tail_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_ellipse_param_result_frame_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_ellipse_param_result_frame_val_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  rat_ellipse_val -> rat_frac_val -> rat_frac_val ->
                  rat_frac_val -> Z -> Z -> Assertion)
               (rat_hyperbola_param_workspace_undef_Z : Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_call_frame_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_workspace_result_Z :
                  Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_after_t2_workspace_Z :
                  Z -> list Z -> list Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_after_addsub_workspace_Z :
                  Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_after_mul_two_t_tail_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_y_tail_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_result_frame_Z :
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
               (rat_ellipse_conic_raw_d_left_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
                (rat_ellipse_conic_raw_d_left_resources_Z :
                   Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z ->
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
                 (rat_ellipse_conic_raw_e_right_ready_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> Z -> Z -> Prop)
                 (rat_ellipse_conic_raw_e_add_ready_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
                 (rat_ellipse_conic_raw_e_add_resources_Z :
                   Z -> Z -> Z -> Assertion)
                  (rat_ellipse_conic_raw_f_square_dot_resources_Z :
                    Z ->
                    list Z -> list Z -> list Z -> list Z ->
                    list Z -> list Z -> list Z -> list Z ->
                    Z -> Z -> Assertion)
                   (rat_ellipse_conic_raw_f_square_cross_resources_Z :
                     Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     Z -> Z -> Assertion)
                   (rat_ellipse_conic_raw_f_ready_Z :
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     Z -> Z -> Prop)
                   (rat_ellipse_conic_raw_f_resources_Z :
                     Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     Z -> Z -> Assertion)
                   (rat_ellipse_conic_raw_pre_resources_Z :
                     Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z ->
                     Z -> Z -> Assertion)
                   (rat_ellipse_conic_raw_dir_norm_ready_resources_Z :
                     Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     Z -> Z -> Assertion)
                   (rat_ellipse_conic_raw_center_dot_ready_resources_Z :
                     Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     Z -> Z -> Assertion)
                   (rat_ellipse_conic_raw_f_rest_resources_Z :
                     Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     Z -> Z -> Assertion)
                   (ellipse_raw_a_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_a_den_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_a_num_Z :
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     Z -> Z -> list Z)
                   (ellipse_raw_a_den_Z :
                     list Z -> list Z -> list Z -> list Z ->
                     Z -> Z -> list Z)
                   (ellipse_raw_b_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_b_den_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_b_base_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_b_base_den_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_b_scaled_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_b_scaled_den_deg_Z : Z -> Z -> Z)
                   (ellipse_dir_xy_num_deg_Z : Z -> Z -> Z)
                   (ellipse_dir_xy_den_deg_Z : Z -> Z -> Z)
                   (ellipse_dir_norm_num_deg_Z : Z -> Z -> Z)
                   (ellipse_dir_norm_den_deg_Z : Z -> Z -> Z)
                   (rat_ellipse_conic_raw_call_frame_Z :
                     Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z ->
                     Z -> Z -> Assertion)
                   (ellipse_raw_f_left1_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_left1_den_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_left2_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_left2_den_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_left_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_left_den_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_scale_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_scale_den_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_tail_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_tail_den_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_num_deg_Z : Z -> Z -> Z)
                   (ellipse_raw_f_den_deg_Z : Z -> Z -> Z)
                   (ellipse_real2_num_Z : list Z -> Z -> list Z)
                   (ellipse_real2_den_Z : list Z -> Z -> list Z)
                   (ellipse_imag2_num_Z : list Z -> Z -> list Z)
                   (ellipse_imag2_den_Z : list Z -> Z -> list Z)
                   (ellipse_dir_norm2_num_deg_Z : Z -> Z -> Z)
                   (ellipse_dir_norm2_den_deg_Z : Z -> Z -> Z)
                   (ellipse_dir_norm_num_Z :
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_dir_norm_den_Z :
                     list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_dir_norm2_num_Z :
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_dir_norm2_den_Z :
                     list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_neg_center_dot2_num_deg_Z : Z -> Z -> Z)
                   (ellipse_neg_center_dot2_den_deg_Z : Z -> Z -> Z)
                   (ellipse_neg_center_dot2_num_Z :
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_neg_center_dot2_den_Z :
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_center_cross2_num_deg_Z : Z -> Z -> Z)
                   (ellipse_center_cross2_den_deg_Z : Z -> Z -> Z)
                   (ellipse_center_cross2_num_Z :
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_center_cross2_den_Z :
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_left1_num_Z :
                     list Z -> list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_left1_den_Z :
                     list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_left2_num_Z :
                     list Z -> list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_left2_den_Z :
                     list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_left_num_Z :
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_left_den_Z :
                     list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_scale_num_Z :
                     list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_scale_den_Z :
                     list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_tail_num_Z :
                     list Z -> list Z -> list Z -> list Z ->
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (ellipse_raw_f_tail_den_Z :
                     list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
                   (rat_ellipse_conic_raw_e_tail_resources_Z :
                     Z -> Z -> Z -> Assertion)
                (rat_ellipse_conic_raw_e_tail_ready_resources_Z :
                   Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> Z -> Z -> Assertion)
                 (rat_ellipse_conic_raw_d_seed_resources_Z :
                   Z -> Z -> Z -> Assertion)
               (rat_point_undef_exists_Z : Z -> Z -> Z -> Z -> Z -> Assertion)
               (rat_poly_store_exists_Z : Z -> Assertion)
               (rat_poly_store_value_exists_Z :
                  Z -> Z -> Z -> list Z -> list Z -> Assertion)
               (rat_poly_undef_exists_Z : Z -> Z -> Z -> Assertion)
               (rat_poly_binary_workspace_core_undef_exists_Z : Z -> Z -> Z -> Assertion)
               (rat_poly_binary_workspace_tmp_undef_exists_Z : Z -> Z -> Z -> Z -> Assertion)
               (rat_poly_binary_workspace_core_store_exists_Z : Z -> Assertion)
               (rat_poly_binary_workspace_tmp_store_exists_Z : Z -> Assertion)
               (rat_poly_general_num_deg_Z : Z -> Z -> Z)
               (rat_poly_general_den_deg_Z : Z -> Z -> Z)
               (rat_poly_square_general_num_deg_Z : Z -> Z -> Z)
               (rat_poly_square_general_den_deg_Z : Z -> Z -> Z)
               (rat_poly_add_general_num_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_add_general_den_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_sub_general_num_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_sub_general_den_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_mul_general_num_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_mul_general_den_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_div_general_num_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_div_general_den_deg_Z : Z -> Z -> Z -> Z -> Z)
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
                (rat_poly_neg_call_ready_Z :
                   list Z -> list Z -> Z -> Z -> Prop)
                (poly_frac_add_call_ready_Z :
                   list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
                (poly_frac_sub_call_ready_Z :
                   list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
                (poly_frac_mul_call_ready_Z :
                   list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
                (poly_frac_div_call_ready_Z :
                   list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
                (rat_poly_mul_general_num_Z :
                   list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_mul_general_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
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
               (rat_poly_div_general_num_Z :
                  list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (rat_poly_div_general_den_Z :
                  list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (ellipse_center_dot_num_deg_Z : Z -> Z -> Z)
               (ellipse_center_dot_den_deg_Z : Z -> Z -> Z)
               (ellipse_center_mul_num_deg_Z : Z -> Z -> Z)
               (ellipse_center_mul_den_deg_Z : Z -> Z -> Z)
               (ellipse_center_dot_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_center_dot_den_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_neg_center_dot_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_neg_center_dot_den_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_imag2_dir_x_num_deg_Z : Z -> Z -> Z)
               (ellipse_imag2_dir_x_den_deg_Z : Z -> Z -> Z)
               (ellipse_imag2_dir_x_num_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
                (ellipse_imag2_dir_x_den_Z :
                   list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_center_cross_num_deg_Z : Z -> Z -> Z)
               (ellipse_center_cross_den_deg_Z : Z -> Z -> Z)
               (ellipse_center_cross_num_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> list Z)
               (ellipse_center_cross_den_Z :
                   list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_real2_dir_y_num_deg_Z : Z -> Z -> Z)
               (ellipse_real2_dir_y_den_deg_Z : Z -> Z -> Z)
               (ellipse_real2_dir_y_num_Z :
                   list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_real2_dir_y_den_Z :
                   list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_raw_d_core_num_deg_Z : Z -> Z -> Z)
               (ellipse_raw_d_core_den_deg_Z : Z -> Z -> Z)
               (ellipse_raw_d_left_core_num_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> list Z)
               (ellipse_raw_d_left_core_den_Z :
                   list Z -> list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> list Z)
               (ellipse_raw_d_right_core_num_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> list Z)
               (ellipse_raw_d_right_core_den_Z :
                   list Z -> list Z -> list Z -> list Z -> list Z ->
                   Z -> Z -> list Z)
               (ellipse_raw_d_term_num_deg_Z : Z -> Z -> Z)
               (ellipse_raw_d_term_den_deg_Z : Z -> Z -> Z)
               (ellipse_raw_d_num_deg_Z : Z -> Z -> Z)
               (ellipse_raw_d_den_deg_Z : Z -> Z -> Z)
               (ellipse_raw_d_left_num_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                   list Z -> Z -> Z -> list Z)
               (ellipse_raw_d_left_den_Z :
                   list Z -> list Z -> list Z -> list Z -> list Z ->
                   list Z -> Z -> Z -> list Z)
               (ellipse_raw_d_right_num_Z :
                   list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                   list Z -> Z -> Z -> list Z)
                (ellipse_raw_d_right_den_Z :
                    list Z -> list Z -> list Z -> list Z -> list Z ->
                    list Z -> Z -> Z -> list Z)
                (ellipse_raw_e_left_num_deg_Z : Z -> Z -> Z)
                (ellipse_raw_e_left_den_deg_Z : Z -> Z -> Z)
                (ellipse_raw_e_right_core_num_deg_Z : Z -> Z -> Z)
                (ellipse_raw_e_right_core_den_deg_Z : Z -> Z -> Z)
                (ellipse_raw_e_right_num_deg_Z : Z -> Z -> Z)
                (ellipse_raw_e_right_den_deg_Z : Z -> Z -> Z)
               (ellipse_raw_e_num_deg_Z : Z -> Z -> Z)
               (ellipse_raw_e_den_deg_Z : Z -> Z -> Z)
                (rat_ellipse_addsub_tmp_len_Z : Z -> Z -> Z -> Z -> Z)
                (rat_hyperbola_addsub_tmp_len_Z : Z -> Z -> Z -> Z -> Z)
               (ellipse_t2_num_Z : list Z -> Z -> list Z)
               (ellipse_t2_den_Z : list Z -> Z -> list Z)
               (ellipse_two_t_num_Z : list Z -> list Z -> Z -> list Z)
               (ellipse_two_t_den_Z : list Z -> list Z -> Z -> list Z)
               (hyperbola_t2_num_Z : list Z -> Z -> list Z)
               (hyperbola_t2_den_Z : list Z -> Z -> list Z)
               (hyperbola_two_t_num_Z : list Z -> list Z -> Z -> list Z)
               (hyperbola_two_t_den_Z : list Z -> list Z -> Z -> list Z)
               (ellipse_one_plus_t2_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_one_plus_t2_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_one_minus_t2_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_one_minus_t2_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_one_plus_t2_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_one_plus_t2_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_one_minus_t2_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_one_minus_t2_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_alpha_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_alpha_den_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_alpha_num_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_alpha_den_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_beta_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_beta_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (hyperbola_beta_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_beta_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (ellipse_real_alpha_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_real_alpha_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_real_alpha_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_real_alpha_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_imag_beta_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_imag_beta_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_imag_beta_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_imag_beta_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_real_coord_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_real_coord_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_real_coord_num_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_real_coord_den_Z :
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_imag_coord_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_imag_coord_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_imag_coord_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_imag_coord_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_x_shift_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_x_shift_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (hyperbola_x_shift_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_x_shift_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (ellipse_y_shift_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_y_shift_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (hyperbola_y_shift_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_y_shift_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> Z -> Z -> list Z)
               (ellipse_out_x_num_Z :
                  list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_out_x_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_out_x_num_Z :
                  list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_out_x_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_out_y_num_Z :
                  list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (ellipse_out_y_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (hyperbola_out_y_num_Z :
                  list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> list Z)
               (hyperbola_out_y_den_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> list Z)
               (ellipse_t2_num_deg_Z : Z -> Z -> Z)
               (ellipse_t2_den_deg_Z : Z -> Z -> Z)
               (hyperbola_t2_num_deg_Z : Z -> Z -> Z)
               (hyperbola_t2_den_deg_Z : Z -> Z -> Z)
               (ellipse_one_plus_t2_num_deg_Z : Z -> Z -> Z)
               (ellipse_one_plus_t2_den_deg_Z : Z -> Z -> Z)
               (ellipse_two_t_num_deg_Z : Z -> Z)
               (ellipse_two_t_den_deg_Z : Z -> Z)
               (hyperbola_two_t_num_deg_Z : Z -> Z)
               (hyperbola_two_t_den_deg_Z : Z -> Z)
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
               (hyperbola_one_plus_t2_num_deg_Z : Z -> Z -> Z)
               (hyperbola_one_plus_t2_den_deg_Z : Z -> Z -> Z)
               (hyperbola_one_minus_t2_num_deg_Z : Z -> Z -> Z)
               (hyperbola_one_minus_t2_den_deg_Z : Z -> Z -> Z)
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

#include "rat_poly_def.h"

/*@ Extern Coq (rat_poly_store_Z : Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Assertion)
               (rat_poly_store_undef_Z : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Assertion)
               (poly_frac_sub_call_frame_Z :
                  Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (poly_frac_mul_call_frame_Z :
                  Z -> Z -> Z ->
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
               (line_intersection_common_ctx_Z :
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Prop)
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
               (line_angle_tmpbuf_undef_Z :
                  Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z ->
                  Assertion)
               (line_intersection_init_frame_Z :
                  Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Assertion)
                (line_intersection_xpre_frame_Z :
                   Z -> Z -> Z ->
                   Z -> Z -> Z -> Z ->
                   Z -> Z -> Z -> Z ->
                   Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                   Z -> Z ->
                   list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                   list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                   Assertion)
               (line_intersection_xpre_rest_frame_Z :
                  Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  Assertion)
                (line_intersection_ypre_frame_Z :
                  Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Assertion)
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
               (line_max_Z : Z -> Z -> Z)
               (line_through_point_angle_positive_call_ready_Z :
                   list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (line_through_point_angle_negative_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (line_through_point_angle_positive_result_frame_Z :
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (line_through_point_angle_negative_result_frame_Z :
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z -> Z -> Z ->
                  Z -> Z ->
                  list Z -> list Z -> list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> list Z -> list Z ->
                  Assertion)
               (rat_angle_wf_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
*/
/*@ include strategies "rat_geo.strategies" */

struct rat_point {
  struct rat_poly x;
  struct rat_poly y;
};

/*
 * A rational angle is stored as the pair (det, dot).
 * For plain lines this naturally represents the geometric angle modulo pi.
 * Later oriented-angle APIs can refine this with extra direction data.
 */
struct rat_angle {
  struct rat_poly det;
  struct rat_poly dot;
};

struct rat_line {
  struct rat_poly A;
  struct rat_poly B;
  struct rat_poly C;
};

/*
 * Hyperbola with rational basis vectors:
 *   U = real_scale * (dir_x, dir_y)
 *   V = imag_scale * (-dir_y, dir_x)
 *
 * A point P on it has P = center + alpha U + beta V and
 * alpha^2 - beta^2 = 1.  The direction vector must be nonzero.
 */
struct rat_hyperbola {
  struct rat_point center;
  struct rat_poly real_scale;
  struct rat_poly imag_scale;
  struct rat_poly dir_x;
  struct rat_poly dir_y;
};

/*
 * Ellipse with rational basis vectors:
 *   U = real_scale * (dir_x, dir_y)
 *   V = imag_scale * (-dir_y, dir_x)
 *
 * A point P on it has P = center + alpha U + beta V and
 * alpha^2 + beta^2 = 1.  This representation is useful when a rational
 * point is already fixed as local (1,0).
 */
struct rat_ellipse {
  struct rat_point center;
  struct rat_poly real_scale;
  struct rat_poly imag_scale;
  struct rat_poly dir_x;
  struct rat_poly dir_y;
};

/*
 * Parabola with rational basis vectors:
 *   U = axial_scale * (dir_x, dir_y)
 *   V = lateral_scale * (-dir_y, dir_x)
 *
 * A point P on it has P = vertex + t^2 U + t V.  This is deliberately
 * separate from center conics because a parabola has a vertex, not a center.
 */
struct rat_parabola {
  struct rat_point vertex;
  struct rat_poly axial_scale;
  struct rat_poly lateral_scale;
  struct rat_poly dir_x;
  struct rat_poly dir_y;
};

/*
 * General conic:
 *   A*x^2 + B*x*y + C*y^2 + D*x + E*y + F = 0.
 *
 * The normalized form divides by the first nonzero coefficient among
 * A, B, C.  Thus A is 1 when possible; otherwise B is 1 when possible;
 * otherwise C is 1.
 */
struct rat_conic {
  struct rat_poly A;
  struct rat_poly B;
  struct rat_poly C;
  struct rat_poly D;
  struct rat_poly E;
  struct rat_poly F;
};

struct rat_line_angle_workspace {
  struct rat_angle out;
  struct rat_poly tmp_mul1;
  struct rat_poly tmp_mul2;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_angle_sum_workspace {
  struct rat_angle out;
  struct rat_poly tmp_mul1;
  struct rat_poly tmp_mul2;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_line_intersection_workspace {
  struct rat_point out;
  struct rat_poly tmp_mul1;
  struct rat_poly tmp_mul2;
  struct rat_poly tmp_x_pre;
  struct rat_poly tmp_y_pre;
  struct rat_poly tmp_det;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_line_from_points_workspace {
  struct rat_line out;
  struct rat_poly tmp_mul1;
  struct rat_poly tmp_mul2;
  int *sub_tmp_a1;
  int *sub_tmp_a2;
  int *sub_tmp_b1;
  int *sub_tmp_b2;
  int *sub_tmp_c1;
  int *sub_tmp_c2;
};

struct rat_line_normalize_workspace {
  struct rat_line out;
  struct rat_poly pad_A;
  struct rat_poly pad_B;
  struct rat_poly pad_C;
  struct rat_poly neg_B;
};

struct rat_line_through_point_angle_workspace {
  struct rat_line out;
  struct rat_poly det_oriented;
  struct rat_poly dot_A;
  struct rat_poly det_B;
  struct rat_poly det_A;
  struct rat_poly dot_B;
  struct rat_poly point_x_pad;
  struct rat_poly point_y_pad;
  struct rat_poly ax;
  struct rat_poly b_y;
  struct rat_poly ax_plus_by;
  struct rat_poly_binary_workspace op_ws;
  int *b_sub_tmp1;
  int *b_sub_tmp2;
  int *c_sub_tmp1;
  int *c_sub_tmp2;
};

struct rat_hyperbola_param_workspace {
  struct rat_point out;
  struct rat_poly t2;
  struct rat_poly one_plus_t2;
  struct rat_poly one_minus_t2;
  struct rat_poly two_t;
  struct rat_poly alpha;
  struct rat_poly beta;
  struct rat_poly real_alpha;
  struct rat_poly imag_beta;
  struct rat_poly real_x;
  struct rat_poly imag_x;
  struct rat_poly real_y;
  struct rat_poly imag_y;
  struct rat_poly x_shift;
  struct rat_poly y_shift;
  struct rat_poly_binary_workspace op_t2;
  struct rat_poly_binary_workspace op_one_plus_t2;
  struct rat_poly_binary_workspace op_one_minus_t2;
  struct rat_poly_binary_workspace op_two_t;
  struct rat_poly_binary_workspace op_alpha;
  struct rat_poly_binary_workspace op_beta;
  struct rat_poly_binary_workspace op_real_alpha;
  struct rat_poly_binary_workspace op_imag_beta;
  struct rat_poly_binary_workspace op_real_x;
  struct rat_poly_binary_workspace op_imag_x;
  struct rat_poly_binary_workspace op_x_shift;
  struct rat_poly_binary_workspace op_out_x;
  struct rat_poly_binary_workspace op_real_y;
  struct rat_poly_binary_workspace op_imag_y;
  struct rat_poly_binary_workspace op_y_shift;
  struct rat_poly_binary_workspace op_out_y;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_ellipse_param_workspace {
  struct rat_point out;
  struct rat_poly t2;
  struct rat_poly one_plus_t2;
  struct rat_poly one_minus_t2;
  struct rat_poly two_t;
  struct rat_poly alpha;
  struct rat_poly beta;
  struct rat_poly real_alpha;
  struct rat_poly imag_beta;
  struct rat_poly real_x;
  struct rat_poly imag_x;
  struct rat_poly real_y;
  struct rat_poly imag_y;
  struct rat_poly x_shift;
  struct rat_poly y_shift;
  struct rat_poly_binary_workspace op_t2;
  struct rat_poly_binary_workspace op_one_plus_t2;
  struct rat_poly_binary_workspace op_one_minus_t2;
  struct rat_poly_binary_workspace op_two_t;
  struct rat_poly_binary_workspace op_alpha;
  struct rat_poly_binary_workspace op_beta;
  struct rat_poly_binary_workspace op_real_alpha;
  struct rat_poly_binary_workspace op_imag_beta;
  struct rat_poly_binary_workspace op_real_x;
  struct rat_poly_binary_workspace op_imag_x;
  struct rat_poly_binary_workspace op_x_shift;
  struct rat_poly_binary_workspace op_out_x;
  struct rat_poly_binary_workspace op_real_y;
  struct rat_poly_binary_workspace op_imag_y;
  struct rat_poly_binary_workspace op_y_shift;
  struct rat_poly_binary_workspace op_out_y;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_parabola_param_workspace {
  struct rat_point out;
  struct rat_poly t2;
  struct rat_poly axial_t2;
  struct rat_poly lateral_t;
  struct rat_poly axial_x;
  struct rat_poly lateral_x;
  struct rat_poly axial_y;
  struct rat_poly lateral_y;
  struct rat_poly x_shift;
  struct rat_poly y_shift;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_center_conic_missed_point_workspace {
  struct rat_point out;
  struct rat_poly real_x;
  struct rat_poly real_y;
  struct rat_poly_binary_workspace op_real_x;
  struct rat_poly_binary_workspace op_real_y;
  struct rat_poly_binary_workspace op_out_x;
  struct rat_poly_binary_workspace op_out_y;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_conic_normalize_workspace {
  struct rat_conic out;
};

struct rat_conic_secant_workspace {
  struct rat_point out;
  struct rat_poly dx;
  struct rat_poly dy;
  struct rat_poly dx2;
  struct rat_poly dy2;
  struct rat_poly dxdy;
  struct rat_poly quad_A;
  struct rat_poly quad_B;
  struct rat_poly quad_C;
  struct rat_poly quad_sum;
  struct rat_poly quad;
  struct rat_poly x0_dx;
  struct rat_poly y0_dy;
  struct rat_poly x0_dy;
  struct rat_poly y0_dx;
  struct rat_poly xy_cross;
  struct rat_poly linear_A_raw;
  struct rat_poly linear_A;
  struct rat_poly linear_B;
  struct rat_poly linear_C_raw;
  struct rat_poly linear_C;
  struct rat_poly linear_D;
  struct rat_poly linear_E;
  struct rat_poly linear_sum1;
  struct rat_poly linear_sum2;
  struct rat_poly linear_sum3;
  struct rat_poly linear;
  struct rat_poly neg_linear;
  struct rat_poly scale;
  struct rat_poly scale_dx;
  struct rat_poly scale_dy;
  struct rat_poly_binary_workspace op_ws;
};

struct rat_parabola_secant_workspace {
  struct rat_point out;
  struct rat_poly line_dx;
  struct rat_poly line_dy;
  struct rat_poly rel_x;
  struct rat_poly rel_y;
  struct rat_poly dir_x2;
  struct rat_poly dir_y2;
  struct rat_poly dir_norm;
  struct rat_poly dir_norm2;
  struct rat_poly axial_dir_norm;
  struct rat_poly lateral2;
  struct rat_poly lateral_norm2;
  struct rat_poly l20_left;
  struct rat_poly l20_right;
  struct rat_poly l20;
  struct rat_poly l1d_left;
  struct rat_poly l1d_right;
  struct rat_poly l1d;
  struct rat_poly l2d_left;
  struct rat_poly l2d_right;
  struct rat_poly l2d;
  struct rat_poly l2d2;
  struct rat_poly quad;
  struct rat_poly linear_axial_pre;
  struct rat_poly linear_axial_raw;
  struct rat_poly linear_axial;
  struct rat_poly linear_lateral;
  struct rat_poly linear;
  struct rat_poly neg_linear;
  struct rat_poly scale;
  struct rat_poly scale_dx;
  struct rat_poly scale_dy;
  struct rat_poly_binary_workspace op_ws;
};

struct rat_hyperbola_conic_workspace {
  struct rat_conic raw;
  struct rat_conic_normalize_workspace normalize_ws;
  struct rat_poly real2;
  struct rat_poly imag2;
  struct rat_poly dir_x2;
  struct rat_poly dir_y2;
  struct rat_poly dir_xy;
  struct rat_poly dir_norm;
  struct rat_poly dir_norm2;
  struct rat_poly center_dot_x;
  struct rat_poly center_dot_y;
  struct rat_poly center_dot;
  struct rat_poly center_cross_x;
  struct rat_poly center_cross_y;
  struct rat_poly center_cross;
  struct rat_poly neg_center_dot;
  struct rat_poly neg_center_dot2;
  struct rat_poly center_cross2;
  struct rat_poly raw_a_left;
  struct rat_poly raw_a_right;
  struct rat_poly raw_b_base;
  struct rat_poly raw_b_sum;
  struct rat_poly raw_c_left;
  struct rat_poly raw_c_right;
  struct rat_poly raw_d_left_seed;
  struct rat_poly raw_d_left_core;
  struct rat_poly raw_d_left;
  struct rat_poly raw_d_right_seed;
  struct rat_poly raw_d_right_core;
  struct rat_poly raw_d_right;
  struct rat_poly raw_e_left_seed;
  struct rat_poly raw_e_left_core;
  struct rat_poly raw_e_left;
  struct rat_poly raw_e_right_seed;
  struct rat_poly raw_e_right_core;
  struct rat_poly raw_e_right;
  struct rat_poly raw_f_left1;
  struct rat_poly raw_f_left2;
  struct rat_poly raw_f_left;
  struct rat_poly raw_f_scale;
  struct rat_poly raw_f_tail;
  struct rat_poly tmp1;
  struct rat_poly tmp2;
  struct rat_poly tmp3;
  struct rat_poly tmp4;
  struct rat_poly tmp5;
  struct rat_poly tmp6;
  struct rat_poly_binary_workspace op_square_real;
  struct rat_poly_binary_workspace op_square_imag;
  struct rat_poly_binary_workspace op_square_dir_x;
  struct rat_poly_binary_workspace op_square_dir_y;
  struct rat_poly_binary_workspace op_mul_dir_xy;
  struct rat_poly_binary_workspace op_add_dir_norm;
  struct rat_poly_binary_workspace op_square_dir_norm;
  struct rat_poly_binary_workspace op_mul_center_dot_x;
  struct rat_poly_binary_workspace op_mul_center_dot_y;
  struct rat_poly_binary_workspace op_add_center_dot;
  struct rat_poly_binary_workspace op_mul_center_cross_x;
  struct rat_poly_binary_workspace op_mul_center_cross_y;
  struct rat_poly_binary_workspace op_sub_center_cross;
  struct rat_poly_binary_workspace op_mul_raw_a1;
  struct rat_poly_binary_workspace op_mul_raw_a2;
  struct rat_poly_binary_workspace op_sub_raw_a;
  struct rat_poly_binary_workspace op_add_raw_b_base;
  struct rat_poly_binary_workspace op_mul_raw_b_base;
  struct rat_poly_binary_workspace op_mul_raw_b_two;
  struct rat_poly_binary_workspace op_mul_raw_c1;
  struct rat_poly_binary_workspace op_mul_raw_c2;
  struct rat_poly_binary_workspace op_sub_raw_c;
  struct rat_poly_binary_workspace op_d_left_seed;
  struct rat_poly_binary_workspace op_d_left_core;
  struct rat_poly_binary_workspace op_d_left_two;
  struct rat_poly_binary_workspace op_d_right_seed;
  struct rat_poly_binary_workspace op_d_right_core;
  struct rat_poly_binary_workspace op_d_right_two;
  struct rat_poly_binary_workspace op_add_raw_d;
  struct rat_poly_binary_workspace op_e_left_seed;
  struct rat_poly_binary_workspace op_e_left_core;
  struct rat_poly_binary_workspace op_e_left_two;
  struct rat_poly_binary_workspace op_e_right_seed;
  struct rat_poly_binary_workspace op_e_right_core;
  struct rat_poly_binary_workspace op_e_right_two;
  struct rat_poly_binary_workspace op_sub_raw_e;
  struct rat_poly_binary_workspace op_square_neg_center;
  struct rat_poly_binary_workspace op_square_center_cross;
  struct rat_poly_binary_workspace op_mul_raw_f_left1;
  struct rat_poly_binary_workspace op_mul_raw_f_left2;
  struct rat_poly_binary_workspace op_sub_raw_f_left;
  struct rat_poly_binary_workspace op_mul_real_imag;
  struct rat_poly_binary_workspace op_norm_tail;
  struct rat_poly_binary_workspace op_sub_raw_f;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_ellipse_conic_workspace {
  struct rat_conic raw;
  struct rat_conic_normalize_workspace normalize_ws;
  struct rat_poly real2;
  struct rat_poly imag2;
  struct rat_poly dir_x2;
  struct rat_poly dir_y2;
  struct rat_poly dir_xy;
  struct rat_poly dir_norm;
  struct rat_poly dir_norm2;
  struct rat_poly center_dot_x;
  struct rat_poly center_dot_y;
  struct rat_poly center_dot;
  struct rat_poly center_cross_x;
  struct rat_poly center_cross_y;
  struct rat_poly center_cross;
  struct rat_poly neg_center_dot;
  struct rat_poly neg_center_dot2;
  struct rat_poly center_cross2;
  struct rat_poly tmp1;
  struct rat_poly tmp2;
  struct rat_poly tmp3;
  struct rat_poly tmp4;
  struct rat_poly tmp5;
  struct rat_poly tmp6;
  struct rat_poly raw_c_left;
  struct rat_poly raw_c_right;
  struct rat_poly raw_d_left_seed;
  struct rat_poly raw_d_left_core;
  struct rat_poly raw_d_left;
  struct rat_poly raw_d_right_seed;
  struct rat_poly raw_d_right_core;
  struct rat_poly raw_d_right;
  struct rat_poly raw_e_left_seed;
  struct rat_poly raw_e_left_core;
  struct rat_poly raw_e_left;
  struct rat_poly raw_e_right_seed;
  struct rat_poly raw_e_right_core;
  struct rat_poly raw_e_right;
  struct rat_poly raw_f_left1;
  struct rat_poly raw_f_left2;
  struct rat_poly raw_f_left;
  struct rat_poly raw_f_scale;
  struct rat_poly raw_f_tail;
  struct rat_poly_binary_workspace op_square_real;
  struct rat_poly_binary_workspace op_square_imag;
  struct rat_poly_binary_workspace op_square_dir_x;
  struct rat_poly_binary_workspace op_square_dir_y;
  struct rat_poly_binary_workspace op_mul_dir_xy;
  struct rat_poly_binary_workspace op_add_dir_norm;
  struct rat_poly_binary_workspace op_square_dir_norm;
  struct rat_poly_binary_workspace op_mul_center_dot_x;
  struct rat_poly_binary_workspace op_mul_center_dot_y;
  struct rat_poly_binary_workspace op_add_center_dot;
  struct rat_poly_binary_workspace op_mul_center_cross_x;
  struct rat_poly_binary_workspace op_mul_center_cross_y;
  struct rat_poly_binary_workspace op_sub_center_cross;
  struct rat_poly_binary_workspace op_mul_raw_a1;
  struct rat_poly_binary_workspace op_mul_raw_a2;
  struct rat_poly_binary_workspace op_add_raw_a;
  struct rat_poly_binary_workspace op_mul_raw_c1;
  struct rat_poly_binary_workspace op_mul_raw_c2;
  struct rat_poly_binary_workspace op_add_raw_c;
  struct rat_poly_binary_workspace op_sub_raw_b_base;
  struct rat_poly_binary_workspace op_mul_raw_b_base;
  struct rat_poly_binary_workspace op_mul_raw_b_two;
  struct rat_poly_binary_workspace op_d_left_seed;
  struct rat_poly_binary_workspace op_d_left_core;
  struct rat_poly_binary_workspace op_d_left_two;
  struct rat_poly_binary_workspace op_d_right_seed;
  struct rat_poly_binary_workspace op_d_right_core;
  struct rat_poly_binary_workspace op_d_right_two;
  struct rat_poly_binary_workspace op_raw_d;
  struct rat_poly_binary_workspace op_e_left_seed;
  struct rat_poly_binary_workspace op_e_left_core;
  struct rat_poly_binary_workspace op_e_left_two;
  struct rat_poly_binary_workspace op_e_right_seed;
  struct rat_poly_binary_workspace op_e_right_core;
  struct rat_poly_binary_workspace op_e_right_two;
  struct rat_poly_binary_workspace op_add_raw_e;
  struct rat_poly_binary_workspace op_square_neg_center;
  struct rat_poly_binary_workspace op_square_center_cross;
  struct rat_poly_binary_workspace op_add_raw_f_left;
  struct rat_poly_binary_workspace op_mul_real_imag;
  struct rat_poly_binary_workspace op_mul_raw_f_scale;
  struct rat_poly_binary_workspace op_square_center;
  struct rat_poly_binary_workspace op_norm_tail;
  struct rat_poly_binary_workspace op_raw_f;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_parabola_conic_workspace {
  struct rat_conic raw;
  struct rat_conic_normalize_workspace normalize_ws;
  struct rat_poly axial_dir_norm;
  struct rat_poly lateral2;
  struct rat_poly lateral_norm2;
  struct rat_poly dir_x2;
  struct rat_poly dir_y2;
  struct rat_poly dir_xy;
  struct rat_poly dir_norm;
  struct rat_poly dir_norm2;
  struct rat_poly vertex_dot_x;
  struct rat_poly vertex_dot_y;
  struct rat_poly vertex_dot;
  struct rat_poly vertex_cross_x;
  struct rat_poly vertex_cross_y;
  struct rat_poly vertex_cross;
  struct rat_poly vertex_cross2;
  struct rat_poly tmp1;
  struct rat_poly tmp2;
  struct rat_poly tmp3;
  struct rat_poly tmp4;
  struct rat_poly tmp5;
  struct rat_poly tmp6;
  int *sub_tmp1;
  int *sub_tmp2;
};

struct rat_line rat_line_make(struct rat_poly A, struct rat_poly B, struct rat_poly C);
void line_angle_impl(struct rat_line_angle_workspace *ws,
                     struct rat_line *l1,
                     struct rat_line *l2);
void line_intersection_impl(struct rat_line_intersection_workspace *ws,
                            struct rat_line *l1,
                            struct rat_line *l2);
void rat_line_from_points_impl(struct rat_line_from_points_workspace *ws,
                               struct rat_point *p1,
                               struct rat_point *p2);
void rat_line_normalize_nonvertical_impl(struct rat_line_normalize_workspace *ws,
                                         struct rat_line *raw,
                                         int target_num_deg,
                                         int target_den_deg);
void rat_line_normalize_vertical_impl(struct rat_line_normalize_workspace *ws,
                                      struct rat_line *raw,
                                      int target_num_deg,
                                      int target_den_deg);
void rat_line_through_point_parallel_impl(struct rat_line_through_point_angle_workspace *ws,
                                          struct rat_line *base,
                                          struct rat_point *point,
                                          int n, int m);
void rat_line_through_point_perpendicular_impl(struct rat_line_through_point_angle_workspace *ws,
                                               struct rat_line *base,
                                               struct rat_point *point,
                                               int n, int m);
void rat_line_through_point_angle_positive_impl(struct rat_line_through_point_angle_workspace *ws,
                                                struct rat_line *base,
                                                struct rat_point *point,
                                                struct rat_angle *angle,
                                                int n, int m);
void rat_line_through_point_angle_negative_impl(struct rat_line_through_point_angle_workspace *ws,
                                                struct rat_line *base,
                                                struct rat_point *point,
                                                struct rat_angle *angle,
                                                int n, int m);
struct rat_hyperbola rat_hyperbola_make(struct rat_point center,
                                        struct rat_poly real_scale,
                                        struct rat_poly imag_scale,
                                        struct rat_poly dir_x,
                                        struct rat_poly dir_y);
struct rat_ellipse rat_ellipse_make(struct rat_point center,
                                    struct rat_poly real_scale,
                                    struct rat_poly imag_scale,
                                    struct rat_poly dir_x,
                                    struct rat_poly dir_y);
struct rat_parabola rat_parabola_make(struct rat_point vertex,
                                      struct rat_poly axial_scale,
                                      struct rat_poly lateral_scale,
                                      struct rat_poly dir_x,
                                      struct rat_poly dir_y);
struct rat_point rat_hyperbola_param_point(struct rat_hyperbola_param_workspace *ws,
                                           struct rat_hyperbola *h,
                                           struct rat_poly *t,
                                           struct rat_poly *one,
                                           struct rat_poly *two);
struct rat_point rat_hyperbola_param_pair(struct rat_hyperbola_param_workspace *ws,
                                          struct rat_hyperbola *h,
                                          struct rat_poly *t,
                                          struct rat_poly *one,
                                          struct rat_poly *two);
struct rat_point rat_hyperbola_missed_point(struct rat_center_conic_missed_point_workspace *ws,
                                            struct rat_hyperbola *h,
                                            struct rat_poly *zero);
void rat_ellipse_param_point_impl(struct rat_ellipse_param_workspace *ws,
                                  struct rat_ellipse *e,
                                  struct rat_poly *t,
                                  struct rat_poly *one,
                                  struct rat_poly *two);
void rat_ellipse_missed_point(struct rat_center_conic_missed_point_workspace *ws,
                              struct rat_ellipse *e,
                              struct rat_poly *zero);
struct rat_point rat_parabola_param_point(struct rat_parabola_param_workspace *ws,
                                          struct rat_parabola *p,
                                          struct rat_poly *t);
struct rat_point rat_parabola_param_pair(struct rat_parabola_param_workspace *ws,
                                         struct rat_parabola *p,
                                         struct rat_poly *t);
struct rat_conic rat_conic_normalize(struct rat_conic_normalize_workspace *ws,
                                     struct rat_conic *raw);
struct rat_conic rat_hyperbola_conic_raw(struct rat_hyperbola_conic_workspace *ws,
                                         struct rat_hyperbola *h,
                                         struct rat_poly *zero,
                                         struct rat_poly *two);
struct rat_conic rat_hyperbola_conic_coeffs(struct rat_hyperbola_conic_workspace *ws,
                                            struct rat_hyperbola *h,
                                            struct rat_poly *zero,
                                            struct rat_poly *two);
void rat_ellipse_conic_raw(struct rat_ellipse_conic_workspace *ws,
                           struct rat_ellipse *e,
                           struct rat_poly *zero,
                           struct rat_poly *two);
struct rat_conic rat_parabola_conic_raw(struct rat_parabola_conic_workspace *ws,
                                        struct rat_parabola *p,
                                        struct rat_poly *zero,
                                        struct rat_poly *two);
struct rat_conic rat_parabola_conic_coeffs(struct rat_parabola_conic_workspace *ws,
                                           struct rat_parabola *p,
                                           struct rat_poly *zero,
                                           struct rat_poly *two);
struct rat_point rat_conic_secant_second_point(struct rat_conic_secant_workspace *ws,
                                               struct rat_conic *conic,
                                               struct rat_point *curve_point,
                                               struct rat_point *given_point,
                                               struct rat_poly *two);
struct rat_point rat_parabola_secant_second_point(struct rat_parabola_secant_workspace *ws,
                                                  struct rat_parabola *p,
                                                  struct rat_point *curve_point,
                                                  struct rat_point *given_point,
                                                  struct rat_poly *two);
