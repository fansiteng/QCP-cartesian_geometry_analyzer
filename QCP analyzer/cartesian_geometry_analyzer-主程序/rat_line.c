#include "rat_line_def.h"
#include "rat_poly_api.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_line_abs_lib */

/*@ Extern Coq (rat_point_val :: *) */
/*@ Extern Coq (rat_line_val :: *) */
/*@ Extern Coq (rat_line_minus_one_val_Z : rat_poly_val) */
/*@ Extern Coq (rat_line_from_points_workspace_val :: *) */
/*@ Extern Coq (rat_line_point_slope_raw_workspace_val :: *) */
/*@ Extern Coq (rat_line_point_slope_workspace_val :: *) */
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
               (rat_line_from_points_workspace_Z : Z -> rat_point_val -> rat_point_val -> Assertion)
               (rat_line_from_points_workspace_store_Z : Z -> rat_point_val -> rat_point_val -> Assertion)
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
               (rat_line_point_slope_raw_workspace_Z : Z -> rat_point_val -> rat_poly_val -> Assertion)
               (rat_line_point_slope_raw_workspace_store_Z : Z -> rat_point_val -> rat_poly_val -> Assertion)
               (rat_line_point_slope_raw_kx_val_Z : rat_point_val -> rat_poly_val -> rat_poly_val)
               (rat_line_point_slope_raw_C_val_Z : rat_point_val -> rat_poly_val -> rat_poly_val)
               (rat_line_point_slope_raw_val_Z : rat_point_val -> rat_poly_val -> rat_poly_val -> rat_line_val)
               (rat_line_point_slope_raw_spec_Z : rat_point_val -> rat_poly_val -> rat_poly_val -> rat_line_val -> Prop)
               (rat_line_point_slope_guard_Z : rat_point_val -> rat_poly_val -> Prop)
               (rat_line_point_slope_workspace_Z : Z -> rat_point_val -> rat_poly_val -> Assertion)
               (rat_line_point_slope_workspace_store_Z : Z -> rat_point_val -> rat_poly_val -> Assertion)
               (rat_line_point_slope_val_Z : rat_point_val -> rat_poly_val -> rat_line_val)
               (rat_line_point_slope_spec_Z : rat_point_val -> rat_poly_val -> rat_line_val -> Prop)
               (rat_line_intersection_guard_Z : rat_line_val -> rat_line_val -> Prop)
               (rat_line_intersection_workspace_Z : Z -> rat_line_val -> rat_line_val -> Assertion)
               (rat_line_intersection_workspace_store_Z : Z -> rat_line_val -> rat_line_val -> Assertion)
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
               (rat_point_distance2_workspace_Z : Z -> rat_point_val -> rat_point_val -> Assertion)
               (rat_point_distance2_workspace_store_Z : Z -> rat_point_val -> rat_point_val -> Assertion)
               (rat_point_distance2_dx_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_dy_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_dx2_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_dy2_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_val_Z : rat_point_val -> rat_point_val -> rat_poly_val)
               (rat_point_distance2_spec_R : rat_point_val -> rat_point_val -> rat_poly_val -> Prop)
               (rat_point_line_distance2_guard_Z : rat_point_val -> rat_line_val -> Prop)
               (rat_point_line_distance2_workspace_Z : Z -> rat_point_val -> rat_line_val -> Assertion)
               (rat_point_line_distance2_workspace_store_Z : Z -> rat_point_val -> rat_line_val -> Assertion)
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
               (rat_lines_parallel_workspace_Z : Z -> rat_line_val -> rat_line_val -> Assertion)
               (rat_lines_parallel_workspace_store_Z : Z -> rat_line_val -> rat_line_val -> Assertion)
               (rat_lines_parallel_result_Z : rat_line_val -> rat_line_val -> Z -> Prop)
               (rat_lines_parallel_spec_R : rat_line_val -> rat_line_val -> Z -> Prop)
               (rat_lines_perpendicular_geom : rat_line_val -> rat_line_val -> Prop)
               (rat_lines_perpendicular_left_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_lines_perpendicular_right_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_lines_perpendicular_sum_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_lines_perpendicular_guard_Z : rat_line_val -> rat_line_val -> Prop)
               (rat_lines_perpendicular_workspace_Z : Z -> rat_line_val -> rat_line_val -> Assertion)
               (rat_lines_perpendicular_workspace_store_Z : Z -> rat_line_val -> rat_line_val -> Assertion)
               (rat_lines_perpendicular_result_Z : rat_line_val -> rat_line_val -> Z -> Prop)
               (rat_lines_perpendicular_spec_R : rat_line_val -> rat_line_val -> Z -> Prop)
               (rat_line_through_point_parallel_ax_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_parallel_by_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_parallel_sum_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_parallel_C_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_parallel_val_Z : rat_point_val -> rat_line_val -> rat_line_val)
               (rat_line_through_point_parallel_guard_Z : rat_point_val -> rat_line_val -> Prop)
               (rat_line_through_point_parallel_workspace_Z : Z -> rat_point_val -> rat_line_val -> Assertion)
               (rat_line_through_point_parallel_workspace_store_Z : Z -> rat_point_val -> rat_line_val -> Assertion)
               (rat_line_through_point_parallel_spec_R : rat_point_val -> rat_line_val -> rat_line_val -> Prop)
               (rat_line_through_point_perpendicular_negA_val_Z : rat_line_val -> rat_poly_val)
               (rat_line_through_point_perpendicular_Ay_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_perpendicular_Bx_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_perpendicular_C_val_Z : rat_point_val -> rat_line_val -> rat_poly_val)
               (rat_line_through_point_perpendicular_val_Z : rat_point_val -> rat_line_val -> rat_line_val)
               (rat_line_through_point_perpendicular_guard_Z : rat_point_val -> rat_line_val -> Prop)
               (rat_line_through_point_perpendicular_workspace_Z : Z -> rat_point_val -> rat_line_val -> Assertion)
               (rat_line_through_point_perpendicular_workspace_store_Z : Z -> rat_point_val -> rat_line_val -> Assertion)
               (rat_line_through_point_perpendicular_spec_R : rat_point_val -> rat_line_val -> rat_line_val -> Prop)
*/
/*@ include strategies "rat_line.strategies" */

void rat_point_from_coords(struct rat_point *out,
                           struct rat_poly *x,
                           struct rat_poly *y)
/*@ With xv yv
    Require rat_poly_store_Z(x, xv) *
            rat_poly_store_Z(y, yv) *
            rat_point_store_undef_Z(out)
    Ensure exists rv,
           rat_point_from_coords_spec_Z(xv, yv, rv) &&
           rat_poly_store_Z(x, xv) *
           rat_poly_store_Z(y, yv) *
           rat_point_store_Z(out, rv)
*/
{
  rat_poly_copy(&(out->x), x);
  rat_poly_copy(&(out->y), y);
}

void rat_line_from_coeffs(struct rat_line *out,
                          struct rat_poly *A,
                          struct rat_poly *B,
                          struct rat_poly *C)
/*@ With Av Bv Cv
    Require rat_poly_store_Z(A, Av) *
            rat_poly_store_Z(B, Bv) *
            rat_poly_store_Z(C, Cv) *
            rat_line_store_undef_Z(out)
    Ensure exists rv,
           rat_line_from_coeffs_spec_Z(Av, Bv, Cv, rv) &&
           rat_poly_store_Z(A, Av) *
           rat_poly_store_Z(B, Bv) *
           rat_poly_store_Z(C, Cv) *
           rat_line_store_Z(out, rv)
*/
{
  rat_poly_copy(&(out->A), A);
  rat_poly_copy(&(out->B), B);
  rat_poly_copy(&(out->C), C);
}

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
    Ensure exists rv,
           rat_line_from_points_spec_Z(p1v, p2v, rv) &&
           rat_point_store_Z(p1, p1v) *
           rat_point_store_Z(p2, p2v) *
           rat_line_store_Z(out, rv) *
           rat_line_from_points_workspace_result_Z(ws, p1v, p2v)
*/
{
  rat_poly_sub(&(ws->A_ws), &(out->A), &(p1->y), &(p2->y));
  rat_poly_sub(&(ws->B_ws), &(out->B), &(p2->x), &(p1->x));
  rat_poly_mul(&(ws->c_left), &(p1->x), &(p2->y));
  rat_poly_mul(&(ws->c_right), &(p2->x), &(p1->y));
  /* C block: finalize C = x1*y2 - x2*y1 using the two prepared products. */
  /*@ Assert store(&p1, struct rat_point*, p1@pre) *
      store(&p2, struct rat_point*, p2@pre) *
      store(&out, struct rat_line*, out@pre) *
      store(&ws, struct rat_line_from_points_workspace*, ws@pre) *
      rat_line_from_points_guard_Z(p1v, p2v) &&
      rat_point_store_Z(p1, p1v) *
      rat_point_store_Z(p2, p2v) *
      rat_poly_store_Z(&(out->A), rat_line_from_points_A_val_Z(p1v, p2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->A_ws),
        rpt_y(p1v),
        rpt_y(p2v)) *
      rat_poly_store_Z(&(out->B), rat_line_from_points_B_val_Z(p1v, p2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->B_ws),
        rpt_x(p2v),
        rpt_x(p1v)) *
      rat_poly_store_Z(
        &(ws->c_left),
        rat_line_from_points_c_left_val_Z(p1v, p2v)) *
      rat_poly_store_Z(
        &(ws->c_right),
        rat_line_from_points_c_right_val_Z(p1v, p2v)) *
      rat_poly_store_undef_Z(&(out->C)) *
      rat_poly_workspace_undef_Z(&(ws->C_ws))
  */
  rat_poly_sub(&(ws->C_ws), &(out->C), &(ws->c_left), &(ws->c_right));
}

static void rat_line_from_point_slope_raw(
    struct rat_line_point_slope_raw_workspace *ws,
    struct rat_line *out,
    struct rat_point *p,
    struct rat_poly *slope,
    struct rat_poly *minus_one)
/*@ With pv slopev minus_onev
    Require rat_line_point_slope_raw_guard_Z(pv, slopev, minus_onev) &&
            rat_point_store_Z(p, pv) *
            rat_poly_store_Z(slope, slopev) *
            rat_poly_store_Z(minus_one, minus_onev) *
            rat_line_store_undef_Z(out) *
            rat_line_point_slope_raw_workspace_Z(ws, pv, slopev)
    Ensure exists rv,
           rat_line_point_slope_raw_spec_Z(
              pv,
              slopev,
              minus_onev,
              rv) &&
            rat_point_store_Z(p, pv) *
            rat_poly_store_Z(slope, slopev) *
            rat_poly_store_Z(minus_one, minus_onev) *
            rat_line_store_Z(out, rv) *
            rat_line_point_slope_raw_workspace_store_Z(ws, pv, slopev)
*/
{
  rat_poly_copy(&(out->A), slope);
  rat_poly_copy(&(out->B), minus_one);
  rat_poly_mul(&(ws->kx), slope, &(p->x));
  /* C block: finalize C = y0 - k*x0 from the prepared product kx. */
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&slope, struct rat_poly*, slope@pre) *
      store(&minus_one, struct rat_poly*, minus_one@pre) *
      store(&out, struct rat_line*, out@pre) *
      store(&ws, struct rat_line_point_slope_raw_workspace*, ws@pre) *
      rat_line_point_slope_raw_guard_Z(pv, slopev, minus_onev) &&
      rat_point_store_Z(p, pv) *
      rat_poly_store_Z(slope, slopev) *
      rat_poly_store_Z(minus_one, minus_onev) *
      rat_poly_store_Z(&(out->A), rat_poly_copy_val_Z(slopev)) *
      rat_poly_store_Z(&(out->B), rat_poly_copy_val_Z(minus_onev)) *
      rat_poly_store_Z(&(ws->kx), rat_line_point_slope_raw_kx_val_Z(pv, slopev)) *
      rat_poly_store_undef_Z(&(out->C)) *
      rat_poly_workspace_undef_Z(&(ws->C_ws))
  */
  rat_poly_sub(&(ws->C_ws), &(out->C), &(p->y), &(ws->kx));
}

void rat_line_from_point_slope(struct rat_line_point_slope_workspace *ws,
                               struct rat_line *out,
                               struct rat_point *p,
                               struct rat_poly *slope)
/*@ With pv slopev
    Require rat_line_point_slope_guard_Z(pv, slopev) &&
            rat_point_store_Z(p, pv) *
            rat_poly_store_Z(slope, slopev) *
            rat_line_store_undef_Z(out) *
            rat_line_point_slope_workspace_Z(ws, pv, slopev)
    Ensure exists rv,
           rat_line_point_slope_spec_Z(
             pv, slopev, rv) &&
           rat_point_store_Z(p, pv) *
           rat_poly_store_Z(slope, slopev) *
           rat_line_store_Z(out, rv) *
           rat_line_point_slope_workspace_store_Z(ws, pv, slopev)
*/
{
  rat_line_from_point_slope_raw(&(ws->raw_ws), out, p, slope, &(ws->minus_one));
  /*@ Assert exists rv,
        rat_line_point_slope_spec_Z(
          pv, slopev, rv) &&
      store(&p, struct rat_point*, p@pre) *
      store(&slope, struct rat_poly*, slope@pre) *
      store(&out, struct rat_line*, out@pre) *
      store(&ws, struct rat_line_point_slope_workspace*, ws@pre) *
      rat_point_store_Z(p@pre, pv) *
      rat_poly_store_Z(slope@pre, slopev) *
      rat_line_store_Z(out@pre, rv) *
      rat_line_point_slope_workspace_store_Z(ws@pre, pv, slopev)
  */
  return;
}

void rat_line_intersection(struct rat_line_intersection_workspace *ws,
                           struct rat_point *out,
                           struct rat_line *l1,
                           struct rat_line *l2)
/*@ With l1v l2v
    Require rat_line_intersection_guard_Z(l1v, l2v) &&
            rat_line_store_Z(l1, l1v) *
            rat_line_store_Z(l2, l2v) *
            rat_point_store_undef_Z(out) *
            rat_line_intersection_workspace_Z(ws, l1v, l2v)
    Ensure exists rv,
           rat_line_intersection_spec_R(l1v, l2v, rv) &&
           rat_line_store_Z(l1, l1v) *
           rat_line_store_Z(l2, l2v) *
           rat_point_store_Z(out, rv) *
           rat_line_intersection_workspace_store_Z(ws, l1v, l2v)
*/
{
  rat_poly_mul(&(ws->det_left), &(l1->A), &(l2->B));
  rat_poly_mul(&(ws->det_right), &(l2->A), &(l1->B));
  /* det block: det_left/det_right are ready; x/y blocks are still parked. */
  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_point*, out@pre) *
      store(&ws, struct rat_line_intersection_workspace*, ws@pre) *
      rat_line_intersection_guard_Z(l1v, l2v) &&

      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *

      rat_poly_store_Z(
        &(ws->det_left),
        rat_line_intersection_det_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->det_right),
        rat_line_intersection_det_right_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->det)) *
      rat_poly_workspace_undef_Z(&(ws->det_ws)) *

      rat_poly_store_undef_Z(&(ws->x_left)) *
      rat_poly_store_undef_Z(&(ws->x_right)) *
      rat_poly_store_undef_Z(&(ws->x_num)) *
      rat_poly_workspace_undef_Z(&(ws->x_ws)) *

      rat_poly_store_undef_Z(&(ws->y_left)) *
      rat_poly_store_undef_Z(&(ws->y_right)) *
      rat_poly_store_undef_Z(&(ws->y_num)) *
      rat_poly_workspace_undef_Z(&(ws->y_ws)) *

      rat_point_store_undef_Z(out)
  */
  rat_poly_sub(&(ws->det_ws), &(ws->det), &(ws->det_left), &(ws->det_right));

  rat_poly_mul(&(ws->x_left), &(l1->B), &(l2->C));
  rat_poly_mul(&(ws->x_right), &(l2->B), &(l1->C));
  /* x numerator block: carry computed det, keep y block parked. */
  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_point*, out@pre) *
      store(&ws, struct rat_line_intersection_workspace*, ws@pre) *
      rat_line_intersection_guard_Z(l1v, l2v) &&

      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *

      rat_poly_store_Z(
        &(ws->det_left),
        rat_line_intersection_det_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->det_right),
        rat_line_intersection_det_right_val_Z(l1v, l2v)) *
      rat_poly_store_Z(&(ws->det), rat_line_intersection_det_val_Z(l1v, l2v)) *
      rat_poly_workspace_undef_Z(&(ws->det_ws)) *

      rat_poly_store_Z(
        &(ws->x_left),
        rat_line_intersection_x_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->x_right),
        rat_line_intersection_x_right_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->x_num)) *
      rat_poly_workspace_undef_Z(&(ws->x_ws)) *

      rat_poly_store_undef_Z(&(ws->y_left)) *
      rat_poly_store_undef_Z(&(ws->y_right)) *
      rat_poly_store_undef_Z(&(ws->y_num)) *
      rat_poly_workspace_undef_Z(&(ws->y_ws)) *

      rat_point_store_undef_Z(out)
  */
  rat_poly_sub(&(ws->x_ws), &(ws->x_num), &(ws->x_left), &(ws->x_right));
  /* x division block: out->x will be produced; det is carried as denominator. */
  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_point*, out@pre) *
      store(&ws, struct rat_line_intersection_workspace*, ws@pre) *
      rat_line_intersection_guard_Z(l1v, l2v) &&

      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *

      rat_poly_store_Z(
        &(ws->det_left),
        rat_line_intersection_det_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->det_right),
        rat_line_intersection_det_right_val_Z(l1v, l2v)) *
      rat_poly_store_Z(&(ws->det), rat_line_intersection_det_val_Z(l1v, l2v)) *
      rat_poly_workspace_undef_Z(&(ws->det_ws)) *

      rat_poly_store_Z(
        &(ws->x_left),
        rat_line_intersection_x_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->x_right),
        rat_line_intersection_x_right_val_Z(l1v, l2v)) *
      rat_poly_store_Z(&(ws->x_num), rat_line_intersection_x_num_val_Z(l1v, l2v)) *
      rat_poly_workspace_undef_Z(&(ws->x_ws)) *

      rat_poly_store_undef_Z(&(ws->y_left)) *
      rat_poly_store_undef_Z(&(ws->y_right)) *
      rat_poly_store_undef_Z(&(ws->y_num)) *
      rat_poly_workspace_undef_Z(&(ws->y_ws)) *

      rat_poly_store_undef_Z(&(out->x)) *
      rat_poly_store_undef_Z(&(out->y))
  */
  rat_poly_div(&(out->x), &(ws->x_num), &(ws->det));

  rat_poly_mul(&(ws->y_left), &(l1->C), &(l2->A));
  rat_poly_mul(&(ws->y_right), &(l2->C), &(l1->A));
  /* y numerator block: carry det and finished out->x, then build y_num. */
  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_point*, out@pre) *
      store(&ws, struct rat_line_intersection_workspace*, ws@pre) *
      rat_line_intersection_guard_Z(l1v, l2v) &&

      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *

      rat_poly_store_Z(
        &(out->x),
        rpt_x(rat_line_intersection_val_Z(l1v, l2v))) *
      rat_poly_store_undef_Z(&(out->y)) *

      rat_poly_store_Z(
        &(ws->det_left),
        rat_line_intersection_det_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->det_right),
        rat_line_intersection_det_right_val_Z(l1v, l2v)) *
      rat_poly_store_Z(&(ws->det), rat_line_intersection_det_val_Z(l1v, l2v)) *
      rat_poly_workspace_undef_Z(&(ws->det_ws)) *

      rat_poly_store_Z(
        &(ws->x_left),
        rat_line_intersection_x_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->x_right),
        rat_line_intersection_x_right_val_Z(l1v, l2v)) *
      rat_poly_store_Z(&(ws->x_num), rat_line_intersection_x_num_val_Z(l1v, l2v)) *
      rat_poly_workspace_undef_Z(&(ws->x_ws)) *

      rat_poly_store_Z(
        &(ws->y_left),
        rat_line_intersection_y_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->y_right),
        rat_line_intersection_y_right_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->y_num)) *
      rat_poly_workspace_undef_Z(&(ws->y_ws))
  */
  rat_poly_sub(&(ws->y_ws), &(ws->y_num), &(ws->y_left), &(ws->y_right));
  /* y division block: finalize out->y from y_num / det. */
  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_point*, out@pre) *
      store(&ws, struct rat_line_intersection_workspace*, ws@pre) *
      rat_line_intersection_guard_Z(l1v, l2v) &&

      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *

      rat_poly_store_Z(
        &(out->x),
        rpt_x(rat_line_intersection_val_Z(l1v, l2v))) *
      rat_poly_store_undef_Z(&(out->y)) *

      rat_poly_store_Z(
        &(ws->det_left),
        rat_line_intersection_det_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->det_right),
        rat_line_intersection_det_right_val_Z(l1v, l2v)) *
      rat_poly_store_Z(&(ws->det), rat_line_intersection_det_val_Z(l1v, l2v)) *
      rat_poly_workspace_undef_Z(&(ws->det_ws)) *

      rat_poly_store_Z(
        &(ws->x_left),
        rat_line_intersection_x_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->x_right),
        rat_line_intersection_x_right_val_Z(l1v, l2v)) *
      rat_poly_store_Z(&(ws->x_num), rat_line_intersection_x_num_val_Z(l1v, l2v)) *
      rat_poly_workspace_undef_Z(&(ws->x_ws)) *

      rat_poly_store_Z(
        &(ws->y_left),
        rat_line_intersection_y_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->y_right),
        rat_line_intersection_y_right_val_Z(l1v, l2v)) *
      rat_poly_store_Z(&(ws->y_num), rat_line_intersection_y_num_val_Z(l1v, l2v)) *
      rat_poly_workspace_undef_Z(&(ws->y_ws))
  */
  rat_poly_div(&(out->y), &(ws->y_num), &(ws->det));
  return;
}

void rat_point_distance2(struct rat_point_distance2_workspace *ws,
                         struct rat_poly *out,
                         struct rat_point *p1,
                         struct rat_point *p2)
/*@ With p1v p2v
    Require rat_point_distance2_guard_Z(p1v, p2v) &&
            rat_point_store_Z(p1, p1v) *
            rat_point_store_Z(p2, p2v) *
            rat_poly_store_undef_Z(out) *
            rat_point_distance2_workspace_Z(ws, p1v, p2v)
    Ensure exists rv,
           rat_point_distance2_spec_R(p1v, p2v, rv) &&
           rat_point_store_Z(p1, p1v) *
           rat_point_store_Z(p2, p2v) *
           rat_poly_store_Z(out, rv) *
           rat_point_distance2_workspace_store_Z(ws, p1v, p2v)
*/
{
  rat_poly_sub(&(ws->dx_ws), &(ws->dx), &(p1->x), &(p2->x));
  rat_poly_sub(&(ws->dy_ws), &(ws->dy), &(p1->y), &(p2->y));
  /* square block: both coordinate differences are ready, then square them. */
  /*@ Assert store(&p1, struct rat_point*, p1@pre) *
      store(&p2, struct rat_point*, p2@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_point_distance2_workspace*, ws@pre) *
      rat_point_distance2_guard_Z(p1v, p2v) &&
      rat_point_store_Z(p1, p1v) *
      rat_point_store_Z(p2, p2v) *
      rat_poly_store_Z(&(ws->dx), rat_point_distance2_dx_val_Z(p1v, p2v)) *
      rat_poly_workspace_undef_Z(&(ws->dx_ws)) *
      rat_poly_store_Z(&(ws->dy), rat_point_distance2_dy_val_Z(p1v, p2v)) *
      rat_poly_workspace_undef_Z(&(ws->dy_ws)) *
      rat_poly_store_undef_Z(&(ws->dx2)) *
      rat_poly_store_undef_Z(&(ws->dy2)) *
      rat_poly_workspace_undef_Z(&(ws->sum_ws)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_square(&(ws->dx2), &(ws->dx));
  rat_poly_square(&(ws->dy2), &(ws->dy));
  /* sum block: finalize dx^2 + dy^2 from the two squared intermediates. */
  /*@ Assert store(&p1, struct rat_point*, p1@pre) *
      store(&p2, struct rat_point*, p2@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_point_distance2_workspace*, ws@pre) *
      rat_point_distance2_guard_Z(p1v, p2v) &&
      rat_point_store_Z(p1, p1v) *
      rat_point_store_Z(p2, p2v) *
      rat_poly_store_Z(&(ws->dx), rat_point_distance2_dx_val_Z(p1v, p2v)) *
      rat_poly_workspace_undef_Z(&(ws->dx_ws)) *
      rat_poly_store_Z(&(ws->dy), rat_point_distance2_dy_val_Z(p1v, p2v)) *
      rat_poly_workspace_undef_Z(&(ws->dy_ws)) *
      rat_poly_store_Z(&(ws->dx2), rat_point_distance2_dx2_val_Z(p1v, p2v)) *
      rat_poly_store_Z(&(ws->dy2), rat_point_distance2_dy2_val_Z(p1v, p2v)) *
      rat_poly_workspace_undef_Z(&(ws->sum_ws)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_add(&(ws->sum_ws), out, &(ws->dx2), &(ws->dy2));
}

void rat_point_line_distance2(struct rat_point_line_distance2_workspace *ws,
                              struct rat_poly *out,
                              struct rat_point *p,
                              struct rat_line *l)
/*@ With pv lv
    Require rat_point_line_distance2_guard_Z(pv, lv) &&
            rat_point_store_Z(p, pv) *
            rat_line_store_Z(l, lv) *
            rat_poly_store_undef_Z(out) *
            rat_point_line_distance2_workspace_Z(ws, pv, lv)
    Ensure exists rv,
           rat_point_line_distance2_spec_R(pv, lv, rv) &&
           rat_point_store_Z(p, pv) *
           rat_line_store_Z(l, lv) *
           rat_poly_store_Z(out, rv) *
           rat_point_line_distance2_workspace_store_Z(ws, pv, lv)
*/
{
  rat_poly_mul(&(ws->ax), &(l->A), &(p->x));
  rat_poly_mul(&(ws->by), &(l->B), &(p->y));
  /* eval-sum block: first build A*x and B*y, then prepare A*x + B*y. */
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_point_line_distance2_workspace*, ws@pre) *
      rat_point_line_distance2_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(&(ws->ax), rat_point_line_distance2_ax_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->by), rat_point_line_distance2_by_val_Z(pv, lv)) *
      rat_poly_workspace_undef_Z(&(ws->norm_ws)) *
      rat_poly_store_undef_Z(&(ws->norm2)) *
      rat_poly_store_undef_Z(&(ws->B2)) *
      rat_poly_store_undef_Z(&(ws->A2)) *
      rat_poly_store_undef_Z(&(ws->eval2)) *
      rat_poly_workspace_undef_Z(&(ws->eval_ws)) *
      rat_poly_store_undef_Z(&(ws->eval)) *
      rat_poly_workspace_undef_Z(&(ws->eval_sum_ws)) *
      rat_poly_store_undef_Z(&(ws->eval_sum)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_add(&(ws->eval_sum_ws), &(ws->eval_sum), &(ws->ax), &(ws->by));
  /* eval block: extend A*x + B*y to the full line evaluation A*x + B*y + C. */
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_point_line_distance2_workspace*, ws@pre) *
      rat_point_line_distance2_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(&(ws->ax), rat_point_line_distance2_ax_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->by), rat_point_line_distance2_by_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->eval_sum), rat_point_line_distance2_eval_sum_val_Z(pv, lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->eval_sum_ws),
        rat_point_line_distance2_ax_val_Z(pv, lv),
        rat_point_line_distance2_by_val_Z(pv, lv)) *
      rat_poly_store_undef_Z(out) *
      rat_poly_workspace_undef_Z(&(ws->norm_ws)) *
      rat_poly_store_undef_Z(&(ws->norm2)) *
      rat_poly_store_undef_Z(&(ws->B2)) *
      rat_poly_store_undef_Z(&(ws->A2)) *
      rat_poly_store_undef_Z(&(ws->eval2)) *
      rat_poly_workspace_undef_Z(&(ws->eval_ws)) *
      rat_poly_store_undef_Z(&(ws->eval))
  */
  rat_poly_add(&(ws->eval_ws), &(ws->eval), &(ws->eval_sum), &(l->C));
  /* square block: square the line evaluation and the two line coefficients. */
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_point_line_distance2_workspace*, ws@pre) *
      rat_point_line_distance2_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(&(ws->ax), rat_point_line_distance2_ax_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->by), rat_point_line_distance2_by_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->eval_sum), rat_point_line_distance2_eval_sum_val_Z(pv, lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->eval_sum_ws),
        rat_point_line_distance2_ax_val_Z(pv, lv),
        rat_point_line_distance2_by_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->eval), rat_point_line_distance2_eval_val_Z(pv, lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->eval_ws),
        rat_point_line_distance2_eval_sum_val_Z(pv, lv),
        rlv_C(lv)) *
      rat_poly_store_undef_Z(out) *
      rat_poly_workspace_undef_Z(&(ws->norm_ws)) *
      rat_poly_store_undef_Z(&(ws->norm2)) *
      rat_poly_store_undef_Z(&(ws->B2)) *
      rat_poly_store_undef_Z(&(ws->A2)) *
      rat_poly_store_undef_Z(&(ws->eval2))
  */
  rat_poly_square(&(ws->eval2), &(ws->eval));
  rat_poly_square(&(ws->A2), &(l->A));
  rat_poly_square(&(ws->B2), &(l->B));
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_point_line_distance2_workspace*, ws@pre) *
      rat_point_line_distance2_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(&(ws->ax), rat_point_line_distance2_ax_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->by), rat_point_line_distance2_by_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->eval_sum), rat_point_line_distance2_eval_sum_val_Z(pv, lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->eval_sum_ws),
        rat_point_line_distance2_ax_val_Z(pv, lv),
        rat_point_line_distance2_by_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->eval), rat_point_line_distance2_eval_val_Z(pv, lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->eval_ws),
        rat_point_line_distance2_eval_sum_val_Z(pv, lv),
        rlv_C(lv)) *
      rat_poly_store_Z(&(ws->eval2), rat_point_line_distance2_eval2_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->A2), rat_line_norm2_A2_val_Z(lv)) *
      rat_poly_store_Z(&(ws->B2), rat_line_norm2_B2_val_Z(lv)) *
      rat_poly_store_undef_Z(out) *
      rat_poly_workspace_undef_Z(&(ws->norm_ws)) *
      rat_poly_store_undef_Z(&(ws->norm2))
  */
  rat_poly_add(&(ws->norm_ws), &(ws->norm2), &(ws->A2), &(ws->B2));
  /* division block: finish eval^2 / (A^2 + B^2). */
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_point_line_distance2_workspace*, ws@pre) *
      rat_point_line_distance2_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(&(ws->ax), rat_point_line_distance2_ax_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->by), rat_point_line_distance2_by_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->eval_sum), rat_point_line_distance2_eval_sum_val_Z(pv, lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->eval_sum_ws),
        rat_point_line_distance2_ax_val_Z(pv, lv),
        rat_point_line_distance2_by_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->eval), rat_point_line_distance2_eval_val_Z(pv, lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->eval_ws),
        rat_point_line_distance2_eval_sum_val_Z(pv, lv),
        rlv_C(lv)) *
      rat_poly_store_Z(&(ws->eval2), rat_point_line_distance2_eval2_val_Z(pv, lv)) *
      rat_poly_store_Z(&(ws->A2), rat_line_norm2_A2_val_Z(lv)) *
      rat_poly_store_Z(&(ws->B2), rat_line_norm2_B2_val_Z(lv)) *
      rat_poly_store_Z(&(ws->norm2), rat_line_norm2_val_Z(lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->norm_ws),
        rat_line_norm2_A2_val_Z(lv),
        rat_line_norm2_B2_val_Z(lv)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_div(out, &(ws->eval2), &(ws->norm2));
}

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
    Ensure rat_parallel_line_distance2_spec_R(
             l1v, l2v, rat_parallel_line_distance2_val_Z(l1v, l2v)) &&
           rat_line_store_Z(l1, l1v) *
           rat_line_store_Z(l2, l2v) *
           rat_poly_store_Z(out, rat_parallel_line_distance2_val_Z(l1v, l2v)) *
           rat_parallel_line_distance2_workspace_store_Z(ws, l1v, l2v)
*/
{
  rat_poly_mul(&(ws->c1a2), &(l1->C), &(l2->A));
  rat_poly_mul(&(ws->c2a1), &(l2->C), &(l1->A));
  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_parallel_line_distance2_workspace*, ws@pre) *
      rat_parallel_line_distance2_guard_Z(l1v, l2v) &&
      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *
      rat_poly_store_Z(
        &(ws->c1a2),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2a1),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->u)) *
      rat_poly_workspace_undef_Z(&(ws->u_ws)) *
      rat_poly_store_undef_Z(&(ws->c1b2)) *
      rat_poly_store_undef_Z(&(ws->c2b1)) *
      rat_poly_store_undef_Z(&(ws->v)) *
      rat_poly_workspace_undef_Z(&(ws->v_ws)) *
      rat_poly_store_undef_Z(&(ws->u2)) *
      rat_poly_store_undef_Z(&(ws->v2)) *
      rat_poly_store_undef_Z(&(ws->numerator)) *
      rat_poly_workspace_undef_Z(&(ws->numerator_ws)) *
      rat_poly_store_undef_Z(&(ws->A1_2)) *
      rat_poly_store_undef_Z(&(ws->B1_2)) *
      rat_poly_store_undef_Z(&(ws->norm1)) *
      rat_poly_workspace_undef_Z(&(ws->norm1_ws)) *
      rat_poly_store_undef_Z(&(ws->A2_2)) *
      rat_poly_store_undef_Z(&(ws->B2_2)) *
      rat_poly_store_undef_Z(&(ws->norm2)) *
      rat_poly_workspace_undef_Z(&(ws->norm2_ws)) *
      rat_poly_store_undef_Z(&(ws->denominator)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_sub(&(ws->u_ws), &(ws->u), &(ws->c1a2), &(ws->c2a1));

  rat_poly_mul(&(ws->c1b2), &(l1->C), &(l2->B));
  rat_poly_mul(&(ws->c2b1), &(l2->C), &(l1->B));
  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_parallel_line_distance2_workspace*, ws@pre) *
      rat_parallel_line_distance2_guard_Z(l1v, l2v) &&
      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *
      rat_poly_store_Z(
        &(ws->c1a2),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2a1),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->u),
        rat_parallel_line_distance2_u_val_Z(l1v, l2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->u_ws),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c1b2),
        rat_parallel_line_distance2_c1b2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2b1),
        rat_parallel_line_distance2_c2b1_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->v)) *
      rat_poly_workspace_undef_Z(&(ws->v_ws)) *
      rat_poly_store_undef_Z(&(ws->u2)) *
      rat_poly_store_undef_Z(&(ws->v2)) *
      rat_poly_store_undef_Z(&(ws->numerator)) *
      rat_poly_workspace_undef_Z(&(ws->numerator_ws)) *
      rat_poly_store_undef_Z(&(ws->A1_2)) *
      rat_poly_store_undef_Z(&(ws->B1_2)) *
      rat_poly_store_undef_Z(&(ws->norm1)) *
      rat_poly_workspace_undef_Z(&(ws->norm1_ws)) *
      rat_poly_store_undef_Z(&(ws->A2_2)) *
      rat_poly_store_undef_Z(&(ws->B2_2)) *
      rat_poly_store_undef_Z(&(ws->norm2)) *
      rat_poly_workspace_undef_Z(&(ws->norm2_ws)) *
      rat_poly_store_undef_Z(&(ws->denominator)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_sub(&(ws->v_ws), &(ws->v), &(ws->c1b2), &(ws->c2b1));

  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_parallel_line_distance2_workspace*, ws@pre) *
      rat_parallel_line_distance2_guard_Z(l1v, l2v) &&
      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *
      rat_poly_store_Z(
        &(ws->c1a2),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2a1),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->u),
        rat_parallel_line_distance2_u_val_Z(l1v, l2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->u_ws),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c1b2),
        rat_parallel_line_distance2_c1b2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2b1),
        rat_parallel_line_distance2_c2b1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->v),
        rat_parallel_line_distance2_v_val_Z(l1v, l2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->v_ws),
        rat_parallel_line_distance2_c1b2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_c2b1_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->u2)) *
      rat_poly_store_undef_Z(&(ws->v2)) *
      rat_poly_store_undef_Z(&(ws->numerator)) *
      rat_poly_workspace_undef_Z(&(ws->numerator_ws)) *
      rat_poly_store_undef_Z(&(ws->A1_2)) *
      rat_poly_store_undef_Z(&(ws->B1_2)) *
      rat_poly_store_undef_Z(&(ws->norm1)) *
      rat_poly_workspace_undef_Z(&(ws->norm1_ws)) *
      rat_poly_store_undef_Z(&(ws->A2_2)) *
      rat_poly_store_undef_Z(&(ws->B2_2)) *
      rat_poly_store_undef_Z(&(ws->norm2)) *
      rat_poly_workspace_undef_Z(&(ws->norm2_ws)) *
      rat_poly_store_undef_Z(&(ws->denominator)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_square(&(ws->u2), &(ws->u));
  rat_poly_square(&(ws->v2), &(ws->v));
  rat_poly_square(&(ws->A1_2), &(l1->A));
  rat_poly_square(&(ws->B1_2), &(l1->B));
  rat_poly_square(&(ws->A2_2), &(l2->A));
  rat_poly_square(&(ws->B2_2), &(l2->B));

  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_parallel_line_distance2_workspace*, ws@pre) *
      rat_parallel_line_distance2_guard_Z(l1v, l2v) &&
      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *
      rat_poly_store_Z(
        &(ws->c1a2),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2a1),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->u),
        rat_parallel_line_distance2_u_val_Z(l1v, l2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->u_ws),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c1b2),
        rat_parallel_line_distance2_c1b2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2b1),
        rat_parallel_line_distance2_c2b1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->v),
        rat_parallel_line_distance2_v_val_Z(l1v, l2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->v_ws),
        rat_parallel_line_distance2_c1b2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_c2b1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->u2),
        rat_parallel_line_distance2_u2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->v2),
        rat_parallel_line_distance2_v2_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->numerator)) *
      rat_poly_workspace_undef_Z(&(ws->numerator_ws)) *
      rat_poly_store_Z(
        &(ws->A1_2),
        rat_parallel_line_distance2_A1_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->B1_2),
        rat_parallel_line_distance2_B1_2_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->norm1)) *
      rat_poly_workspace_undef_Z(&(ws->norm1_ws)) *
      rat_poly_store_Z(
        &(ws->A2_2),
        rat_parallel_line_distance2_A2_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->B2_2),
        rat_parallel_line_distance2_B2_2_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->norm2)) *
      rat_poly_workspace_undef_Z(&(ws->norm2_ws)) *
      rat_poly_store_undef_Z(&(ws->denominator)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_add(&(ws->numerator_ws), &(ws->numerator), &(ws->u2), &(ws->v2));

  rat_poly_add(&(ws->norm1_ws), &(ws->norm1), &(ws->A1_2), &(ws->B1_2));

  rat_poly_add(&(ws->norm2_ws), &(ws->norm2), &(ws->A2_2), &(ws->B2_2));

  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_parallel_line_distance2_workspace*, ws@pre) *
      rat_parallel_line_distance2_guard_Z(l1v, l2v) &&
      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *
      rat_poly_store_Z(
        &(ws->c1a2),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2a1),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->u),
        rat_parallel_line_distance2_u_val_Z(l1v, l2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->u_ws),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c1b2),
        rat_parallel_line_distance2_c1b2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2b1),
        rat_parallel_line_distance2_c2b1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->v),
        rat_parallel_line_distance2_v_val_Z(l1v, l2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->v_ws),
        rat_parallel_line_distance2_c1b2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_c2b1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->u2),
        rat_parallel_line_distance2_u2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->v2),
        rat_parallel_line_distance2_v2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->numerator),
        rat_parallel_line_distance2_numerator_val_Z(l1v, l2v)) *
      rat_poly_add_workspace_result_Z(
        &(ws->numerator_ws),
        rat_parallel_line_distance2_u2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_v2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->A1_2),
        rat_parallel_line_distance2_A1_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->B1_2),
        rat_parallel_line_distance2_B1_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->norm1),
        rat_parallel_line_distance2_norm1_val_Z(l1v, l2v)) *
      rat_poly_add_workspace_result_Z(
        &(ws->norm1_ws),
        rat_parallel_line_distance2_A1_2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_B1_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->A2_2),
        rat_parallel_line_distance2_A2_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->B2_2),
        rat_parallel_line_distance2_B2_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->norm2),
        rat_parallel_line_distance2_norm2_val_Z(l1v, l2v)) *
      rat_poly_add_workspace_result_Z(
        &(ws->norm2_ws),
        rat_parallel_line_distance2_A2_2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_B2_2_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->denominator)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_mul(&(ws->denominator), &(ws->norm1), &(ws->norm2));

  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&out, struct rat_poly*, out@pre) *
      store(&ws, struct rat_parallel_line_distance2_workspace*, ws@pre) *
      rat_parallel_line_distance2_guard_Z(l1v, l2v) &&
      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *
      rat_poly_store_Z(
        &(ws->c1a2),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2a1),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->u),
        rat_parallel_line_distance2_u_val_Z(l1v, l2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->u_ws),
        rat_parallel_line_distance2_c1a2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_c2a1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c1b2),
        rat_parallel_line_distance2_c1b2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->c2b1),
        rat_parallel_line_distance2_c2b1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->v),
        rat_parallel_line_distance2_v_val_Z(l1v, l2v)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->v_ws),
        rat_parallel_line_distance2_c1b2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_c2b1_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->u2),
        rat_parallel_line_distance2_u2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->v2),
        rat_parallel_line_distance2_v2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->numerator),
        rat_parallel_line_distance2_numerator_val_Z(l1v, l2v)) *
      rat_poly_add_workspace_result_Z(
        &(ws->numerator_ws),
        rat_parallel_line_distance2_u2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_v2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->A1_2),
        rat_parallel_line_distance2_A1_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->B1_2),
        rat_parallel_line_distance2_B1_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->norm1),
        rat_parallel_line_distance2_norm1_val_Z(l1v, l2v)) *
      rat_poly_add_workspace_result_Z(
        &(ws->norm1_ws),
        rat_parallel_line_distance2_A1_2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_B1_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->A2_2),
        rat_parallel_line_distance2_A2_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->B2_2),
        rat_parallel_line_distance2_B2_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->norm2),
        rat_parallel_line_distance2_norm2_val_Z(l1v, l2v)) *
      rat_poly_add_workspace_result_Z(
        &(ws->norm2_ws),
        rat_parallel_line_distance2_A2_2_val_Z(l1v, l2v),
        rat_parallel_line_distance2_B2_2_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->denominator),
        rat_parallel_line_distance2_denominator_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(out)
  */
  rat_poly_div(out, &(ws->numerator), &(ws->denominator));
}

int rat_lines_parallel(struct rat_lines_parallel_workspace *ws,
                       struct rat_line *l1,
                       struct rat_line *l2)
/*@ With l1v l2v
    Require rat_lines_parallel_guard_Z(l1v, l2v) &&
            rat_line_store_Z(l1, l1v) *
            rat_line_store_Z(l2, l2v) *
            rat_lines_parallel_workspace_Z(ws, l1v, l2v)
    Ensure rat_lines_parallel_spec_R(l1v, l2v, __return) &&
           rat_line_store_Z(l1, l1v) *
           rat_line_store_Z(l2, l2v) *
           rat_lines_parallel_workspace_store_Z(ws, l1v, l2v)
*/
{
  rat_poly_mul(&(ws->left), &(l1->A), &(l2->B));
  rat_poly_mul(&(ws->right), &(l2->A), &(l1->B));
  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&ws, struct rat_lines_parallel_workspace*, ws@pre) *
      rat_lines_parallel_guard_Z(l1v, l2v) &&
      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *
      rat_poly_store_Z(
        &(ws->left),
        rat_lines_parallel_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->right),
        rat_lines_parallel_right_val_Z(l1v, l2v)) *
      rat_poly_workspace_undef_Z(&(ws->eq_ws))
  */
  return rat_poly_eq(&(ws->eq_ws), &(ws->left), &(ws->right));
}

int rat_lines_perpendicular(struct rat_lines_perpendicular_workspace *ws,
                            struct rat_line *l1,
                            struct rat_line *l2)
/*@ With l1v l2v
    Require rat_lines_perpendicular_guard_Z(l1v, l2v) &&
            rat_line_store_Z(l1, l1v) *
            rat_line_store_Z(l2, l2v) *
            rat_lines_perpendicular_workspace_Z(ws, l1v, l2v)
    Ensure rat_lines_perpendicular_spec_R(l1v, l2v, __return) &&
           rat_line_store_Z(l1, l1v) *
           rat_line_store_Z(l2, l2v) *
           rat_lines_perpendicular_workspace_store_Z(ws, l1v, l2v)
*/
{
  rat_poly_mul(&(ws->left), &(l1->A), &(l2->A));
  rat_poly_mul(&(ws->right), &(l1->B), &(l2->B));
  /*@ Assert store(&l1, struct rat_line*, l1@pre) *
      store(&l2, struct rat_line*, l2@pre) *
      store(&ws, struct rat_lines_perpendicular_workspace*, ws@pre) *
      rat_lines_perpendicular_guard_Z(l1v, l2v) &&
      rat_line_store_Z(l1, l1v) *
      rat_line_store_Z(l2, l2v) *
      rat_poly_store_Z(
        &(ws->left),
        rat_lines_perpendicular_left_val_Z(l1v, l2v)) *
      rat_poly_store_Z(
        &(ws->right),
        rat_lines_perpendicular_right_val_Z(l1v, l2v)) *
      rat_poly_store_undef_Z(&(ws->sum)) *
      rat_poly_workspace_undef_Z(&(ws->sum_ws))
  */
  rat_poly_add(&(ws->sum_ws), &(ws->sum), &(ws->left), &(ws->right));
  return rat_poly_is_zero(&(ws->sum));
}

void rat_line_through_point_parallel(
    struct rat_line_through_point_parallel_workspace *ws,
    struct rat_line *out,
    struct rat_point *p,
    struct rat_line *l)
/*@ With pv lv
    Require rat_line_through_point_parallel_guard_Z(pv, lv) &&
            rat_point_store_Z(p, pv) *
            rat_line_store_Z(l, lv) *
            rat_line_store_undef_Z(out) *
            rat_line_through_point_parallel_workspace_Z(ws, pv, lv)
    Ensure rat_line_through_point_parallel_spec_R(
             pv, lv, rat_line_through_point_parallel_val_Z(pv, lv)) &&
           rat_point_store_Z(p, pv) *
           rat_line_store_Z(l, lv) *
           rat_line_store_Z(out, rat_line_through_point_parallel_val_Z(pv, lv)) *
           rat_line_through_point_parallel_workspace_store_Z(ws, pv, lv)
*/
{
  rat_poly_mul(&(ws->ax), &(l->A), &(p->x));
  rat_poly_mul(&(ws->by), &(l->B), &(p->y));
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_line*, out@pre) *
      store(&ws, struct rat_line_through_point_parallel_workspace*, ws@pre) *
      rat_line_through_point_parallel_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(
        &(ws->ax),
        rat_line_through_point_parallel_ax_val_Z(pv, lv)) *
      rat_poly_store_Z(
        &(ws->by),
        rat_line_through_point_parallel_by_val_Z(pv, lv)) *
      rat_line_store_undef_Z(out) *
      rat_poly_store_undef_Z(&(ws->sum)) *
      rat_poly_workspace_undef_Z(&(ws->sum_ws)) *
      rat_poly_store_undef_Z(&(ws->C))
  */
  rat_poly_add(&(ws->sum_ws), &(ws->sum), &(ws->ax), &(ws->by));
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_line*, out@pre) *
      store(&ws, struct rat_line_through_point_parallel_workspace*, ws@pre) *
      rat_line_through_point_parallel_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(
        &(ws->ax),
        rat_line_through_point_parallel_ax_val_Z(pv, lv)) *
      rat_poly_store_Z(
        &(ws->by),
        rat_line_through_point_parallel_by_val_Z(pv, lv)) *
      rat_poly_store_Z(
        &(ws->sum),
        rat_line_through_point_parallel_sum_val_Z(pv, lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->sum_ws),
        rat_line_through_point_parallel_ax_val_Z(pv, lv),
        rat_line_through_point_parallel_by_val_Z(pv, lv)) *
      rat_line_store_undef_Z(out) *
      rat_poly_store_undef_Z(&(ws->C))
  */
  rat_poly_neg(&(ws->C), &(ws->sum));
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_line*, out@pre) *
      store(&ws, struct rat_line_through_point_parallel_workspace*, ws@pre) *
      rat_line_through_point_parallel_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(
        &(ws->ax),
        rat_line_through_point_parallel_ax_val_Z(pv, lv)) *
      rat_poly_store_Z(
        &(ws->by),
        rat_line_through_point_parallel_by_val_Z(pv, lv)) *
      rat_poly_store_Z(
        &(ws->sum),
        rat_line_through_point_parallel_sum_val_Z(pv, lv)) *
      rat_poly_add_workspace_result_Z(
        &(ws->sum_ws),
        rat_line_through_point_parallel_ax_val_Z(pv, lv),
        rat_line_through_point_parallel_by_val_Z(pv, lv)) *
      rat_poly_store_Z(
        &(ws->C),
        rat_line_through_point_parallel_C_val_Z(pv, lv)) *
      rat_line_store_undef_Z(out)
  */
  rat_line_from_coeffs(out, &(l->A), &(l->B), &(ws->C));
}

void rat_line_through_point_perpendicular(
    struct rat_line_through_point_perpendicular_workspace *ws,
    struct rat_line *out,
    struct rat_point *p,
    struct rat_line *l)
/*@ With pv lv
    Require rat_line_through_point_perpendicular_guard_Z(pv, lv) &&
            rat_point_store_Z(p, pv) *
            rat_line_store_Z(l, lv) *
            rat_line_store_undef_Z(out) *
            rat_line_through_point_perpendicular_workspace_Z(ws, pv, lv)
    Ensure rat_line_through_point_perpendicular_spec_R(
             pv, lv, rat_line_through_point_perpendicular_val_Z(pv, lv)) &&
           rat_point_store_Z(p, pv) *
           rat_line_store_Z(l, lv) *
           rat_line_store_Z(out, rat_line_through_point_perpendicular_val_Z(pv, lv)) *
           rat_line_through_point_perpendicular_workspace_store_Z(ws, pv, lv)
*/
{
  rat_poly_neg(&(ws->negA), &(l->A));
  rat_poly_mul(&(ws->Ay), &(l->A), &(p->y));
  rat_poly_mul(&(ws->Bx), &(l->B), &(p->x));
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_line*, out@pre) *
      store(&ws, struct rat_line_through_point_perpendicular_workspace*, ws@pre) *
      rat_line_through_point_perpendicular_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(
        &(ws->negA),
        rat_line_through_point_perpendicular_negA_val_Z(lv)) *
      rat_poly_store_Z(
        &(ws->Ay),
        rat_line_through_point_perpendicular_Ay_val_Z(pv, lv)) *
      rat_poly_store_Z(
        &(ws->Bx),
        rat_line_through_point_perpendicular_Bx_val_Z(pv, lv)) *
      rat_line_store_undef_Z(out) *
      rat_poly_store_undef_Z(&(ws->C)) *
      rat_poly_workspace_undef_Z(&(ws->C_ws))
  */
  rat_poly_sub(&(ws->C_ws), &(ws->C), &(ws->Ay), &(ws->Bx));
  /*@ Assert store(&p, struct rat_point*, p@pre) *
      store(&l, struct rat_line*, l@pre) *
      store(&out, struct rat_line*, out@pre) *
      store(&ws, struct rat_line_through_point_perpendicular_workspace*, ws@pre) *
      rat_line_through_point_perpendicular_guard_Z(pv, lv) &&
      rat_point_store_Z(p, pv) *
      rat_line_store_Z(l, lv) *
      rat_poly_store_Z(
        &(ws->negA),
        rat_line_through_point_perpendicular_negA_val_Z(lv)) *
      rat_poly_store_Z(
        &(ws->Ay),
        rat_line_through_point_perpendicular_Ay_val_Z(pv, lv)) *
      rat_poly_store_Z(
        &(ws->Bx),
        rat_line_through_point_perpendicular_Bx_val_Z(pv, lv)) *
      rat_poly_store_Z(
        &(ws->C),
        rat_line_through_point_perpendicular_C_val_Z(pv, lv)) *
      rat_poly_sub_workspace_result_Z(
        &(ws->C_ws),
        rat_line_through_point_perpendicular_Ay_val_Z(pv, lv),
        rat_line_through_point_perpendicular_Bx_val_Z(pv, lv)) *
      rat_line_store_undef_Z(out)
  */
  rat_line_from_coeffs(out, &(l->B), &(ws->negA), &(ws->C));
}
