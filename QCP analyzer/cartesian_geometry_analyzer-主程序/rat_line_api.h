#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_LINE_API_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_LINE_API_H

#include "rat_line_def.h"
#include "rat_poly_api.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_line_abs_lib */

/*@ Extern Coq (rat_point_val :: *) */
/*@ Extern Coq (rat_line_val :: *) */
/*@ Extern Coq (rat_line_from_points_workspace_val :: *) */
/*@ Extern Coq (rat_line_point_slope_raw_workspace_val :: *) */
/*@ Extern Coq (rat_line_point_slope_workspace_val :: *) */
/*@ Extern Coq (rat_line_intersection_workspace_val :: *) */
/*@ Extern Coq (rat_point_distance2_workspace_val :: *) */
/*@ Extern Coq (rat_point_line_distance2_workspace_val :: *) */
/*@ Extern Coq (rat_parallel_line_distance2_workspace_val :: *) */
/*@ Extern Coq (rat_lines_parallel_workspace_val :: *) */
/*@ Extern Coq (rat_lines_perpendicular_workspace_val :: *) */
/*@ Extern Coq (rat_line_through_point_parallel_workspace_val :: *) */
/*@ Extern Coq (rat_line_through_point_perpendicular_workspace_val :: *) */
/*@ Extern Coq (rpt_x : rat_point_val -> rat_poly_val)
               (rpt_y : rat_point_val -> rat_poly_val)
               (rpv_num : rat_poly_val -> list Z)
               (rlv_A : rat_line_val -> rat_poly_val)
               (rlv_B : rat_line_val -> rat_poly_val)
               (rlv_C : rat_line_val -> rat_poly_val)
               (rlfp_c_left : rat_line_from_points_workspace_val -> rat_poly_val)
               (rlfp_c_right : rat_line_from_points_workspace_val -> rat_poly_val)
               (rlfp_A_ws : rat_line_from_points_workspace_val -> rat_poly_workspace_val)
               (rlfp_B_ws : rat_line_from_points_workspace_val -> rat_poly_workspace_val)
               (rlfp_C_ws : rat_line_from_points_workspace_val -> rat_poly_workspace_val)
               (rlps_kx : rat_line_point_slope_raw_workspace_val -> rat_poly_val)
               (rlps_C_ws : rat_line_point_slope_raw_workspace_val -> rat_poly_workspace_val)
               (rlpsw_minus_one : rat_line_point_slope_workspace_val -> rat_poly_val)
               (rlpsw_raw_ws : rat_line_point_slope_workspace_val -> rat_line_point_slope_raw_workspace_val)
               (rli_det_left : rat_line_intersection_workspace_val -> rat_poly_val)
               (rli_det_right : rat_line_intersection_workspace_val -> rat_poly_val)
               (rli_det : rat_line_intersection_workspace_val -> rat_poly_val)
               (rli_x_left : rat_line_intersection_workspace_val -> rat_poly_val)
               (rli_x_right : rat_line_intersection_workspace_val -> rat_poly_val)
               (rli_x_num : rat_line_intersection_workspace_val -> rat_poly_val)
               (rli_y_left : rat_line_intersection_workspace_val -> rat_poly_val)
               (rli_y_right : rat_line_intersection_workspace_val -> rat_poly_val)
               (rli_y_num : rat_line_intersection_workspace_val -> rat_poly_val)
               (rli_det_ws : rat_line_intersection_workspace_val -> rat_poly_workspace_val)
               (rli_x_ws : rat_line_intersection_workspace_val -> rat_poly_workspace_val)
               (rli_y_ws : rat_line_intersection_workspace_val -> rat_poly_workspace_val)
               (rpd2_dx : rat_point_distance2_workspace_val -> rat_poly_val)
               (rpd2_dy : rat_point_distance2_workspace_val -> rat_poly_val)
               (rpd2_dx2 : rat_point_distance2_workspace_val -> rat_poly_val)
               (rpd2_dy2 : rat_point_distance2_workspace_val -> rat_poly_val)
               (rpd2_dx_ws : rat_point_distance2_workspace_val -> rat_poly_workspace_val)
               (rpd2_dy_ws : rat_point_distance2_workspace_val -> rat_poly_workspace_val)
               (rpd2_sum_ws : rat_point_distance2_workspace_val -> rat_poly_workspace_val)
               (rpld2_ax : rat_point_line_distance2_workspace_val -> rat_poly_val)
               (rpld2_by : rat_point_line_distance2_workspace_val -> rat_poly_val)
               (rpld2_eval_sum : rat_point_line_distance2_workspace_val -> rat_poly_val)
               (rpld2_eval : rat_point_line_distance2_workspace_val -> rat_poly_val)
               (rpld2_eval2 : rat_point_line_distance2_workspace_val -> rat_poly_val)
               (rpld2_A2 : rat_point_line_distance2_workspace_val -> rat_poly_val)
               (rpld2_B2 : rat_point_line_distance2_workspace_val -> rat_poly_val)
               (rpld2_norm2 : rat_point_line_distance2_workspace_val -> rat_poly_val)
               (rpld2_eval_sum_ws : rat_point_line_distance2_workspace_val -> rat_poly_workspace_val)
               (rpld2_eval_ws : rat_point_line_distance2_workspace_val -> rat_poly_workspace_val)
               (rpld2_norm_ws : rat_point_line_distance2_workspace_val -> rat_poly_workspace_val)
               (rplld2_c1a2 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_c2a1 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_u : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_c1b2 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_c2b1 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_v : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_u2 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_v2 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_numerator : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_A1_2 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_B1_2 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_norm1 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_A2_2 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_B2_2 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_norm2 : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_denominator : rat_parallel_line_distance2_workspace_val -> rat_poly_val)
               (rplld2_u_ws : rat_parallel_line_distance2_workspace_val -> rat_poly_workspace_val)
               (rplld2_v_ws : rat_parallel_line_distance2_workspace_val -> rat_poly_workspace_val)
               (rplld2_numerator_ws : rat_parallel_line_distance2_workspace_val -> rat_poly_workspace_val)
               (rplld2_norm1_ws : rat_parallel_line_distance2_workspace_val -> rat_poly_workspace_val)
               (rplld2_norm2_ws : rat_parallel_line_distance2_workspace_val -> rat_poly_workspace_val)
               (rlp_left : rat_lines_parallel_workspace_val -> rat_poly_val)
               (rlp_right : rat_lines_parallel_workspace_val -> rat_poly_val)
               (rlp_eq_ws : rat_lines_parallel_workspace_val -> rat_poly_workspace_val)
               (rlperp_left : rat_lines_perpendicular_workspace_val -> rat_poly_val)
               (rlperp_right : rat_lines_perpendicular_workspace_val -> rat_poly_val)
               (rlperp_sum : rat_lines_perpendicular_workspace_val -> rat_poly_val)
               (rlperp_sum_ws : rat_lines_perpendicular_workspace_val -> rat_poly_workspace_val)
               (rltpp_ax : rat_line_through_point_parallel_workspace_val -> rat_poly_val)
               (rltpp_by : rat_line_through_point_parallel_workspace_val -> rat_poly_val)
               (rltpp_sum : rat_line_through_point_parallel_workspace_val -> rat_poly_val)
               (rltpp_C : rat_line_through_point_parallel_workspace_val -> rat_poly_val)
               (rltpp_sum_ws : rat_line_through_point_parallel_workspace_val -> rat_poly_workspace_val)
               (rltperp_negA : rat_line_through_point_perpendicular_workspace_val -> rat_poly_val)
               (rltperp_Ay : rat_line_through_point_perpendicular_workspace_val -> rat_poly_val)
               (rltperp_Bx : rat_line_through_point_perpendicular_workspace_val -> rat_poly_val)
               (rltperp_C : rat_line_through_point_perpendicular_workspace_val -> rat_poly_val)
               (rltperp_C_ws : rat_line_through_point_perpendicular_workspace_val -> rat_poly_workspace_val)
*/
/*@ Extern Coq (rat_point_store_Z : Z -> rat_point_val -> Assertion)
               (rat_point_store_undef_Z : Z -> Assertion)
               (rat_line_store_Z : Z -> rat_line_val -> Assertion)
               (rat_line_store_undef_Z : Z -> Assertion)
               (rat_point_from_coords_val_Z : rat_poly_val -> rat_poly_val -> rat_point_val)
               (rat_point_from_coords_spec_Z : rat_poly_val -> rat_poly_val -> rat_point_val -> Prop)
               (rat_line_from_coeffs_val_Z : rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_line_val)
               (rat_line_from_coeffs_spec_Z : rat_poly_val -> rat_poly_val -> rat_poly_val -> rat_line_val -> Prop)
               (rat_line_from_points_guard_Z : rat_point_val -> rat_point_val -> Prop)
               (rat_line_from_points_workspace_Z : Z -> rat_line_from_points_workspace_val -> rat_point_val -> rat_point_val -> Assertion)
               (rat_line_from_points_workspace_store_Z : Z -> rat_line_from_points_workspace_val -> rat_point_val -> rat_point_val -> Assertion)
               (rat_line_from_points_workspace_undef_Z : Z -> Assertion)
               (rat_line_from_points_workspace_result_Z : Z -> rat_point_val -> rat_point_val -> Assertion)
               (rat_line_from_points_A_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_line_from_points_B_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_line_from_points_C_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_line_from_points_c_left_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_line_from_points_c_right_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_line_from_points_val_Z : rat_point_val -> rat_point_val -> rat_line_val)
               (rat_line_from_points_spec_Z : rat_point_val -> rat_point_val -> rat_line_val -> Prop)
               (rat_line_minus_one_spec_Z : rat_poly_val -> Prop)
               (rat_line_point_slope_raw_guard_Z : rat_point_val -> rat_poly_val -> rat_poly_val -> Prop)
               (rat_line_point_slope_raw_workspace_Z : Z -> rat_line_point_slope_raw_workspace_val -> rat_point_val -> rat_poly_val -> Assertion)
               (rat_line_point_slope_raw_workspace_store_Z : Z -> rat_line_point_slope_raw_workspace_val -> rat_point_val -> rat_poly_val -> Assertion)
               (rat_line_point_slope_raw_kx_val_Z : rat_point_val -> rat_poly_val -> rat_poly_val)
               (rat_line_point_slope_raw_C_val_Z : rat_point_val -> rat_poly_val -> rat_poly_val)
               (rat_line_point_slope_raw_val_Z : rat_point_val -> rat_poly_val -> rat_poly_val -> rat_line_val)
               (rat_line_point_slope_raw_spec_Z : rat_point_val -> rat_poly_val -> rat_poly_val -> rat_line_val -> Prop)
               (rat_line_point_slope_guard_Z : rat_line_point_slope_workspace_val -> rat_point_val -> rat_poly_val -> Prop)
               (rat_line_point_slope_workspace_Z : Z -> rat_line_point_slope_workspace_val -> rat_point_val -> rat_poly_val -> Assertion)
               (rat_line_point_slope_workspace_store_Z : Z -> rat_line_point_slope_workspace_val -> rat_point_val -> rat_poly_val -> Assertion)
               (rat_line_point_slope_val_Z : rat_line_point_slope_workspace_val -> rat_point_val -> rat_poly_val -> rat_line_val)
               (rat_line_point_slope_spec_Z : rat_line_point_slope_workspace_val -> rat_point_val -> rat_poly_val -> rat_line_val -> Prop)
               (rat_line_intersection_guard_Z : rat_line_val -> rat_line_val -> Prop)
               (rat_line_intersection_workspace_Z : Z -> rat_line_intersection_workspace_val -> rat_line_val -> rat_line_val -> Assertion)
               (rat_line_intersection_workspace_store_Z : Z -> rat_line_intersection_workspace_val -> rat_line_val -> rat_line_val -> Assertion)
               (rat_line_intersection_det_left_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_line_intersection_det_right_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_line_intersection_det_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_line_intersection_x_left_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_line_intersection_x_right_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_line_intersection_x_num_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_line_intersection_y_left_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_line_intersection_y_right_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_line_intersection_y_num_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_line_intersection_val_Z : rat_line_val -> rat_line_val -> rat_point_val)
               (rat_line_intersection_spec_R : rat_line_val -> rat_line_val -> rat_point_val -> Prop)
               (rat_point_distance2_guard_Z : rat_point_val -> rat_point_val -> Prop)
               (rat_point_distance2_workspace_Z : Z -> rat_point_distance2_workspace_val -> rat_point_val -> rat_point_val -> Assertion)
               (rat_point_distance2_workspace_store_Z : Z -> rat_point_distance2_workspace_val -> rat_point_val -> rat_point_val -> Assertion)
               (rat_point_distance2_dx_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_dy_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_dx2_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_dy2_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_spec_R : rat_point_val -> rat_point_val -> rat_poly_val -> Prop)
               (rat_point_line_distance2_guard_Z : rat_point_val -> rat_line_val -> Prop)
               (rat_point_line_distance2_workspace_Z : Z -> rat_point_line_distance2_workspace_val -> rat_point_val -> rat_line_val -> Assertion)
               (rat_point_line_distance2_workspace_store_Z : Z -> rat_point_line_distance2_workspace_val -> rat_point_val -> rat_line_val -> Assertion)
               (rat_point_line_distance2_ax_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_point_line_distance2_by_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_point_line_distance2_eval_sum_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_point_line_distance2_eval_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_point_line_distance2_eval2_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_norm2_A2_val_Z : rat_line_val -> rat_poly_val)
               (rat_line_norm2_B2_val_Z : rat_line_val -> rat_poly_val)
               (rat_line_norm2_val_Z : rat_line_val -> rat_poly_val)
               (rat_point_line_distance2_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_point_line_distance2_spec_R : rat_point_val -> rat_line_val -> rat_poly_val -> Prop)
               (rat_lines_parallel_geom : rat_line_val -> rat_line_val -> Prop)
               (rat_parallel_line_distance2_guard_Z : rat_line_val -> rat_line_val -> Prop)
               (rat_parallel_line_distance2_workspace_Z : Z -> rat_line_val -> rat_line_val -> Assertion)
               (rat_parallel_line_distance2_workspace_store_Z : Z -> rat_line_val -> rat_line_val -> Assertion)
               (rat_parallel_line_distance2_c1a2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_c2a1_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_u_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_c1b2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_c2b1_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_v_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_u2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_v2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_numerator_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_A1_2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_B1_2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_norm1_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_A2_2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_B2_2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_norm2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_denominator_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_parallel_line_distance2_spec_R : rat_line_val -> rat_line_val -> rat_poly_val -> Prop)
               (rat_line_eval_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_point_on : rat_point_val -> rat_line_val -> Prop)
               (rat_lines_parallel_left_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_lines_parallel_right_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_lines_parallel_guard_Z : rat_line_val -> rat_line_val -> Prop)
               (rat_lines_parallel_workspace_Z : Z -> rat_lines_parallel_workspace_val -> rat_line_val -> rat_line_val -> Assertion)
               (rat_lines_parallel_workspace_store_Z : Z -> rat_lines_parallel_workspace_val -> rat_line_val -> rat_line_val -> Assertion)
               (rat_lines_parallel_result_Z : rat_line_val -> rat_line_val -> Z -> Prop)
               (rat_lines_parallel_spec_R : rat_line_val -> rat_line_val -> Z -> Prop)
               (rat_lines_perpendicular_geom : rat_line_val -> rat_line_val -> Prop)
               (rat_lines_perpendicular_left_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_lines_perpendicular_right_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_lines_perpendicular_sum_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_lines_perpendicular_guard_Z : rat_line_val -> rat_line_val -> Prop)
               (rat_lines_perpendicular_workspace_Z : Z -> rat_lines_perpendicular_workspace_val -> rat_line_val -> rat_line_val -> Assertion)
               (rat_lines_perpendicular_workspace_store_Z : Z -> rat_lines_perpendicular_workspace_val -> rat_line_val -> rat_line_val -> Assertion)
               (rat_lines_perpendicular_result_Z : rat_line_val -> rat_line_val -> Z -> Prop)
               (rat_lines_perpendicular_spec_R : rat_line_val -> rat_line_val -> Z -> Prop)
               (rat_line_through_point_parallel_ax_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_parallel_by_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_parallel_sum_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_parallel_C_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_parallel_val_Z : rat_point_val -> rat_line_val -> rat_line_val)
               (rat_line_through_point_parallel_guard_Z : rat_point_val -> rat_line_val -> Prop)
               (rat_line_through_point_parallel_workspace_Z : Z -> rat_line_through_point_parallel_workspace_val -> rat_point_val -> rat_line_val -> Assertion)
               (rat_line_through_point_parallel_workspace_store_Z : Z -> rat_line_through_point_parallel_workspace_val -> rat_point_val -> rat_line_val -> Assertion)
               (rat_line_through_point_parallel_spec_R : rat_point_val -> rat_line_val -> rat_line_val -> Prop)
               (rat_line_through_point_perpendicular_negA_val_Z : rat_line_val -> rat_poly_val)
               (rat_line_through_point_perpendicular_Ay_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_perpendicular_Bx_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_perpendicular_C_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_perpendicular_val_Z : rat_point_val -> rat_line_val -> rat_line_val)
               (rat_line_through_point_perpendicular_guard_Z : rat_point_val -> rat_line_val -> Prop)
               (rat_line_through_point_perpendicular_workspace_Z : Z -> rat_line_through_point_perpendicular_workspace_val -> rat_point_val -> rat_line_val -> Assertion)
               (rat_line_through_point_perpendicular_workspace_store_Z : Z -> rat_line_through_point_perpendicular_workspace_val -> rat_point_val -> rat_line_val -> Assertion)
               (rat_line_through_point_perpendicular_spec_R : rat_point_val -> rat_line_val -> rat_line_val -> Prop)
*/

void rat_point_from_coords(struct rat_point *out,
                           struct rat_poly *x,
                           struct rat_poly *y)
/*@ With xv yv
    Require rat_poly_store_Z(x, xv) *
            rat_poly_store_Z(y, yv) *
            rat_point_store_undef_Z(out)
    Ensure rat_point_from_coords_spec_Z(xv, yv, rat_point_from_coords_val_Z(xv, yv)) &&
           rat_poly_store_Z(x, xv) *
           rat_poly_store_Z(y, yv) *
           rat_point_store_Z(out, rat_point_from_coords_val_Z(xv, yv))
*/
;

void rat_line_from_coeffs(struct rat_line *out,
                          struct rat_poly *A,
                          struct rat_poly *B,
                          struct rat_poly *C)
/*@ With Av Bv Cv
    Require rat_poly_store_Z(A, Av) *
            rat_poly_store_Z(B, Bv) *
            rat_poly_store_Z(C, Cv) *
            rat_line_store_undef_Z(out)
    Ensure rat_line_from_coeffs_spec_Z(Av, Bv, Cv, rat_line_from_coeffs_val_Z(Av, Bv, Cv)) &&
           rat_poly_store_Z(A, Av) *
           rat_poly_store_Z(B, Bv) *
           rat_poly_store_Z(C, Cv) *
           rat_line_store_Z(out, rat_line_from_coeffs_val_Z(Av, Bv, Cv))
*/
;

void rat_line_from_points(struct rat_line_from_points_workspace *ws,
                          struct rat_line *out,
                          struct rat_point *p1,
                          struct rat_point *p2)
/*@ With p1v p2v
    Require rat_line_from_points_guard_Z(p1v, p2v) &&
            rat_point_store_Z(p1, p1v) *
            rat_point_store_Z(p2, p2v) *
            rat_line_store_undef_Z(out) *
            rat_line_from_points_workspace_undef_Z(ws)
    Ensure rat_line_from_points_spec_Z(p1v, p2v, rat_line_from_points_val_Z(p1v, p2v)) &&
           rat_point_store_Z(p1, p1v) *
           rat_point_store_Z(p2, p2v) *
           rat_line_store_Z(out, rat_line_from_points_val_Z(p1v, p2v)) *
           rat_line_from_points_workspace_result_Z(ws, p1v, p2v)
*/
;

void rat_line_from_point_slope(struct rat_line_point_slope_workspace *ws,
                               struct rat_line *out,
                               struct rat_point *p,
                               struct rat_poly *slope)
/*@ With pv slopev oldw
    Require rat_line_point_slope_guard_Z(oldw, pv, slopev) &&
            rat_point_store_Z(p, pv) *
            rat_poly_store_Z(slope, slopev) *
            rat_line_store_undef_Z(out) *
            rat_line_point_slope_workspace_Z(ws, oldw, pv, slopev)
    Ensure rat_line_point_slope_spec_Z(oldw, pv, slopev, rat_line_point_slope_val_Z(oldw, pv, slopev)) &&
           rat_point_store_Z(p, pv) *
           rat_poly_store_Z(slope, slopev) *
           rat_line_store_Z(out, rat_line_point_slope_val_Z(oldw, pv, slopev)) *
           rat_line_point_slope_workspace_store_Z(ws, oldw, pv, slopev)
*/
;

void rat_line_intersection(struct rat_line_intersection_workspace *ws,
                           struct rat_point *out,
                           struct rat_line *l1,
                           struct rat_line *l2)
/*@ With l1v l2v oldw
    Require rat_line_intersection_guard_Z(l1v, l2v) &&
            rat_line_store_Z(l1, l1v) *
            rat_line_store_Z(l2, l2v) *
            rat_point_store_undef_Z(out) *
            rat_line_intersection_workspace_Z(ws, oldw, l1v, l2v)
    Ensure rat_line_intersection_spec_R(l1v, l2v, rat_line_intersection_val_Z(l1v, l2v)) &&
           rat_line_store_Z(l1, l1v) *
           rat_line_store_Z(l2, l2v) *
           rat_point_store_Z(out, rat_line_intersection_val_Z(l1v, l2v)) *
           rat_line_intersection_workspace_store_Z(ws, oldw, l1v, l2v)
*/
;

void rat_point_distance2(struct rat_point_distance2_workspace *ws,
                         struct rat_poly *out,
                         struct rat_point *p1,
                         struct rat_point *p2)
/*@ With p1v p2v oldw
    Require rat_point_distance2_guard_Z(p1v, p2v) &&
            rat_point_store_Z(p1, p1v) *
            rat_point_store_Z(p2, p2v) *
            rat_poly_store_undef_Z(out) *
            rat_point_distance2_workspace_Z(ws, oldw, p1v, p2v)
    Ensure rat_point_distance2_spec_R(p1v, p2v, rat_point_distance2_val_Z(p1v, p2v)) &&
           rat_point_store_Z(p1, p1v) *
           rat_point_store_Z(p2, p2v) *
           rat_poly_store_Z(out, rat_point_distance2_val_Z(p1v, p2v)) *
           rat_point_distance2_workspace_store_Z(ws, oldw, p1v, p2v)
*/
;

void rat_point_line_distance2(struct rat_point_line_distance2_workspace *ws,
                              struct rat_poly *out,
                              struct rat_point *p,
                              struct rat_line *l)
/*@ With pv lv oldw
    Require rat_point_line_distance2_guard_Z(pv, lv) &&
            rat_point_store_Z(p, pv) *
            rat_line_store_Z(l, lv) *
            rat_poly_store_undef_Z(out) *
            rat_point_line_distance2_workspace_Z(ws, oldw, pv, lv)
    Ensure rat_point_line_distance2_spec_R(pv, lv, rat_point_line_distance2_val_Z(pv, lv)) &&
           rat_point_store_Z(p, pv) *
           rat_line_store_Z(l, lv) *
           rat_poly_store_Z(out, rat_point_line_distance2_val_Z(pv, lv)) *
           rat_point_line_distance2_workspace_store_Z(ws, oldw, pv, lv)
*/
;

void rat_parallel_line_distance2(struct rat_parallel_line_distance2_workspace *ws,
                                 struct rat_poly *out,
                                 struct rat_line *l1,
                                 struct rat_line *l2)
/*@ With l1v l2v
    Require rat_parallel_line_distance2_guard_Z(l1v, l2v) &&
            rat_line_store_Z(l1, l1v) *
            rat_line_store_Z(l2, l2v) *
            rat_poly_store_undef_Z(out) *
            rat_parallel_line_distance2_workspace_Z(ws, l1v, l2v)
    Ensure rat_parallel_line_distance2_spec_R(l1v, l2v, rat_parallel_line_distance2_val_Z(l1v, l2v)) &&
           rat_line_store_Z(l1, l1v) *
           rat_line_store_Z(l2, l2v) *
           rat_poly_store_Z(out, rat_parallel_line_distance2_val_Z(l1v, l2v)) *
           rat_parallel_line_distance2_workspace_store_Z(ws, l1v, l2v)
*/
;

int rat_lines_parallel(struct rat_lines_parallel_workspace *ws,
                       struct rat_line *l1,
                       struct rat_line *l2)
/*@ With l1v l2v oldw
    Require rat_lines_parallel_guard_Z(l1v, l2v) &&
            rat_line_store_Z(l1, l1v) *
            rat_line_store_Z(l2, l2v) *
            rat_lines_parallel_workspace_Z(ws, oldw, l1v, l2v)
    Ensure rat_line_store_Z(l1, l1v) *
           rat_line_store_Z(l2, l2v) *
           rat_lines_parallel_workspace_store_Z(ws, oldw, l1v, l2v) &&
           rat_lines_parallel_spec_R(l1v, l2v, __return)
*/
;

int rat_lines_perpendicular(struct rat_lines_perpendicular_workspace *ws,
                            struct rat_line *l1,
                            struct rat_line *l2)
/*@ With l1v l2v oldw
    Require rat_lines_perpendicular_guard_Z(l1v, l2v) &&
            rat_line_store_Z(l1, l1v) *
            rat_line_store_Z(l2, l2v) *
            rat_lines_perpendicular_workspace_Z(ws, oldw, l1v, l2v)
    Ensure rat_line_store_Z(l1, l1v) *
           rat_line_store_Z(l2, l2v) *
           rat_lines_perpendicular_workspace_store_Z(ws, oldw, l1v, l2v) &&
           rat_lines_perpendicular_spec_R(l1v, l2v, __return)
*/
;

void rat_line_through_point_parallel(
    struct rat_line_through_point_parallel_workspace *ws,
    struct rat_line *out,
    struct rat_point *p,
    struct rat_line *l)
/*@ With pv lv oldw
    Require rat_line_through_point_parallel_guard_Z(pv, lv) &&
            rat_point_store_Z(p, pv) *
            rat_line_store_Z(l, lv) *
            rat_line_store_undef_Z(out) *
            rat_line_through_point_parallel_workspace_Z(ws, oldw, pv, lv)
    Ensure rat_line_through_point_parallel_spec_R(pv, lv, rat_line_through_point_parallel_val_Z(pv, lv)) &&
           rat_point_store_Z(p, pv) *
           rat_line_store_Z(l, lv) *
           rat_line_store_Z(out, rat_line_through_point_parallel_val_Z(pv, lv)) *
           rat_line_through_point_parallel_workspace_store_Z(ws, oldw, pv, lv)
*/
;

void rat_line_through_point_perpendicular(
    struct rat_line_through_point_perpendicular_workspace *ws,
    struct rat_line *out,
    struct rat_point *p,
    struct rat_line *l)
/*@ With pv lv oldw
    Require rat_line_through_point_perpendicular_guard_Z(pv, lv) &&
            rat_point_store_Z(p, pv) *
            rat_line_store_Z(l, lv) *
            rat_line_store_undef_Z(out) *
            rat_line_through_point_perpendicular_workspace_Z(ws, oldw, pv, lv)
    Ensure rat_line_through_point_perpendicular_spec_R(pv, lv, rat_line_through_point_perpendicular_val_Z(pv, lv)) &&
           rat_point_store_Z(p, pv) *
           rat_line_store_Z(l, lv) *
           rat_line_store_Z(out, rat_line_through_point_perpendicular_val_Z(pv, lv)) *
           rat_line_through_point_perpendicular_workspace_store_Z(ws, oldw, pv, lv)
*/
;

#endif
