#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_ANGLE_API_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_ANGLE_API_H

#include "rat_angle_def.h"
#include "rat_line_api.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_angle_abs_lib */

/*@ Extern Coq (rat_angle_val :: *) */
/*@ Extern Coq (rav_det : rat_angle_val -> rat_poly_val)
               (rav_dot : rat_angle_val -> rat_poly_val)
               (rat_angle_store_Z : Z -> rat_angle_val -> Assertion)
               (rat_angle_store_undef_Z : Z -> Assertion)
               (rat_angle_from_det_dot_guard_Z : rat_poly_val -> rat_poly_val -> Prop)
               (rat_angle_from_det_dot_val_Z : rat_poly_val -> rat_poly_val -> rat_angle_val)
               (rat_angle_from_det_dot_spec_Z : rat_poly_val -> rat_poly_val -> rat_angle_val -> Prop)
               (rat_angle_from_lines_det_left_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_angle_from_lines_det_right_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_angle_from_lines_dot_left_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_angle_from_lines_dot_right_val_Z : rat_line_val -> rat_line_val -> rat_poly_val)
               (rat_angle_from_lines_val_Z : rat_line_val -> rat_line_val -> rat_angle_val)
               (rat_angle_from_lines_guard_Z : rat_line_val -> rat_line_val -> Prop)
               (rat_angle_from_lines_workspace_undef_Z : Z -> Assertion)
               (rat_angle_from_lines_workspace_result_Z : Z -> rat_line_val -> rat_line_val -> Assertion)
               (rat_angle_from_lines_spec_R : rat_line_val -> rat_line_val -> rat_angle_val -> Prop)
               (rat_angle_tan_guard_Z : rat_angle_val -> Prop)
               (rat_angle_tan_val_Z : rat_angle_val -> rat_poly_val)
               (rat_angle_tan_spec_R : rat_angle_val -> rat_poly_val -> Prop)
               (rat_angle_eq_left_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_eq_right_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_eq_guard_Z : rat_angle_val -> rat_angle_val -> Prop)
               (rat_angle_eq_workspace_undef_Z : Z -> Assertion)
               (rat_angle_eq_workspace_result_Z : Z -> rat_angle_val -> rat_angle_val -> Assertion)
               (rat_angle_eq_spec_R : rat_angle_val -> rat_angle_val -> Z -> Prop)
               (rat_angle_add_det_left_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_add_det_right_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_add_dot_left_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_add_dot_right_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_add_val_Z : rat_angle_val -> rat_angle_val -> rat_angle_val)
               (rat_angle_add_guard_Z : rat_angle_val -> rat_angle_val -> Prop)
               (rat_angle_add_workspace_undef_Z : Z -> Assertion)
               (rat_angle_add_workspace_result_Z : Z -> rat_angle_val -> rat_angle_val -> Assertion)
               (rat_angle_add_spec_R : rat_angle_val -> rat_angle_val -> rat_angle_val -> Prop)
               (rat_angle_sub_det_left_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_sub_det_right_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_sub_dot_left_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_sub_dot_right_val_Z : rat_angle_val -> rat_angle_val -> rat_poly_val)
               (rat_angle_sub_val_Z : rat_angle_val -> rat_angle_val -> rat_angle_val)
               (rat_angle_sub_guard_Z : rat_angle_val -> rat_angle_val -> Prop)
               (rat_angle_sub_workspace_undef_Z : Z -> Assertion)
               (rat_angle_sub_workspace_result_Z : Z -> rat_angle_val -> rat_angle_val -> Assertion)
               (rat_angle_sub_spec_R : rat_angle_val -> rat_angle_val -> rat_angle_val -> Prop)
               (rat_line_rotate_positive_A_left_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_A_right_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_A_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_B_left_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_B_right_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_B_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_ax_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_by_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_sum_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_C_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_positive_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_line_val)
               (rat_line_rotate_positive_guard_Z : rat_point_val -> rat_line_val -> rat_angle_val -> Prop)
               (rat_line_rotate_positive_workspace_undef_Z : Z -> Assertion)
               (rat_line_rotate_positive_workspace_result_Z : Z -> rat_point_val -> rat_line_val -> rat_angle_val -> Assertion)
               (rat_line_rotate_positive_spec_R : rat_point_val -> rat_line_val -> rat_angle_val -> rat_line_val -> Prop)
               (rat_line_rotate_negative_A_left_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_A_right_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_A_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_B_left_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_B_right_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_B_val_Z : rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_ax_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_by_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_sum_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_C_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_poly_val)
               (rat_line_rotate_negative_val_Z : rat_point_val -> rat_line_val -> rat_angle_val -> rat_line_val)
               (rat_line_rotate_negative_guard_Z : rat_point_val -> rat_line_val -> rat_angle_val -> Prop)
               (rat_line_rotate_negative_workspace_undef_Z : Z -> Assertion)
               (rat_line_rotate_negative_workspace_result_Z : Z -> rat_point_val -> rat_line_val -> rat_angle_val -> Assertion)
               (rat_line_rotate_negative_spec_R : rat_point_val -> rat_line_val -> rat_angle_val -> rat_line_val -> Prop)
*/

void rat_angle_from_det_dot(struct rat_angle *out,
                            struct rat_poly *det,
                            struct rat_poly *dot)
/*@ With detv dotv
    Require rat_angle_from_det_dot_guard_Z(detv, dotv) &&
            rat_poly_store_Z(det, detv) *
            rat_poly_store_Z(dot, dotv) *
            rat_angle_store_undef_Z(out)
    Ensure exists rv,
           rat_angle_from_det_dot_spec_Z(detv, dotv, rv) &&
           rat_poly_store_Z(det, detv) *
           rat_poly_store_Z(dot, dotv) *
           rat_angle_store_Z(out, rv)
*/
;

void rat_angle_from_lines(struct rat_line_angle_workspace *ws,
                          struct rat_angle *out,
                          struct rat_line *l1,
                          struct rat_line *l2)
/*@ With l1v l2v
    Require rat_angle_from_lines_guard_Z(l1v, l2v) &&
            rat_line_store_Z(l1, l1v) *
            rat_line_store_Z(l2, l2v) *
            rat_angle_store_undef_Z(out) *
            rat_angle_from_lines_workspace_undef_Z(ws)
    Ensure exists rv,
           rat_angle_from_lines_spec_R(l1v, l2v, rv) &&
           rat_line_store_Z(l1, l1v) *
           rat_line_store_Z(l2, l2v) *
           rat_angle_store_Z(out, rv) *
           rat_angle_from_lines_workspace_result_Z(ws, l1v, l2v)
*/
;

void rat_angle_tan(struct rat_poly *out, struct rat_angle *a)
/*@ With av
    Require rat_angle_tan_guard_Z(av) &&
            rat_angle_store_Z(a, av) *
            rat_poly_store_undef_Z(out)
    Ensure exists rv,
           rat_angle_tan_spec_R(av, rv) &&
           rat_angle_store_Z(a, av) *
           rat_poly_store_Z(out, rv)
*/
;

int rat_angle_eq(struct rat_angle_eq_workspace *ws,
                 struct rat_angle *a1,
                 struct rat_angle *a2)
/*@ With a1v a2v
    Require rat_angle_eq_guard_Z(a1v, a2v) &&
            rat_angle_store_Z(a1, a1v) *
            rat_angle_store_Z(a2, a2v) *
            rat_angle_eq_workspace_undef_Z(ws)
    Ensure rat_angle_eq_spec_R(a1v, a2v, __return) &&
           rat_angle_store_Z(a1, a1v) *
           rat_angle_store_Z(a2, a2v) *
           rat_angle_eq_workspace_result_Z(ws, a1v, a2v)
*/
;

void rat_angle_add(struct rat_angle_binary_workspace *ws,
                   struct rat_angle *out,
                   struct rat_angle *a1,
                   struct rat_angle *a2)
/*@ With a1v a2v
    Require rat_angle_add_guard_Z(a1v, a2v) &&
            rat_angle_store_Z(a1, a1v) *
            rat_angle_store_Z(a2, a2v) *
            rat_angle_store_undef_Z(out) *
            rat_angle_add_workspace_undef_Z(ws)
    Ensure exists rv,
           rat_angle_add_spec_R(a1v, a2v, rv) &&
           rat_angle_store_Z(a1, a1v) *
           rat_angle_store_Z(a2, a2v) *
           rat_angle_store_Z(out, rv) *
           rat_angle_add_workspace_result_Z(ws, a1v, a2v)
*/
;

void rat_angle_sub(struct rat_angle_binary_workspace *ws,
                   struct rat_angle *out,
                   struct rat_angle *a1,
                   struct rat_angle *a2)
/*@ With a1v a2v
    Require rat_angle_sub_guard_Z(a1v, a2v) &&
            rat_angle_store_Z(a1, a1v) *
            rat_angle_store_Z(a2, a2v) *
            rat_angle_store_undef_Z(out) *
            rat_angle_sub_workspace_undef_Z(ws)
    Ensure exists rv,
           rat_angle_sub_spec_R(a1v, a2v, rv) &&
           rat_angle_store_Z(a1, a1v) *
           rat_angle_store_Z(a2, a2v) *
           rat_angle_store_Z(out, rv) *
           rat_angle_sub_workspace_result_Z(ws, a1v, a2v)
*/
;

void rat_line_rotate_positive(struct rat_line_rotate_workspace *ws,
                              struct rat_line *out,
                              struct rat_point *p,
                              struct rat_line *base,
                              struct rat_angle *angle)
/*@ With pv lv av
    Require rat_line_rotate_positive_guard_Z(pv, lv, av) &&
            rat_point_store_Z(p, pv) *
            rat_line_store_Z(base, lv) *
            rat_angle_store_Z(angle, av) *
            rat_line_store_undef_Z(out) *
            rat_line_rotate_positive_workspace_undef_Z(ws)
    Ensure exists rv,
           rat_line_rotate_positive_spec_R(pv, lv, av, rv) &&
           rat_point_store_Z(p, pv) *
           rat_line_store_Z(base, lv) *
           rat_angle_store_Z(angle, av) *
           rat_line_store_Z(out, rv) *
           rat_line_rotate_positive_workspace_result_Z(ws, pv, lv, av)
*/
;

void rat_line_rotate_negative(struct rat_line_rotate_workspace *ws,
                              struct rat_line *out,
                              struct rat_point *p,
                              struct rat_line *base,
                              struct rat_angle *angle)
/*@ With pv lv av
    Require rat_line_rotate_negative_guard_Z(pv, lv, av) &&
            rat_point_store_Z(p, pv) *
            rat_line_store_Z(base, lv) *
            rat_angle_store_Z(angle, av) *
            rat_line_store_undef_Z(out) *
            rat_line_rotate_negative_workspace_undef_Z(ws)
    Ensure exists rv,
           rat_line_rotate_negative_spec_R(pv, lv, av, rv) &&
           rat_point_store_Z(p, pv) *
           rat_line_store_Z(base, lv) *
           rat_angle_store_Z(angle, av) *
           rat_line_store_Z(out, rv) *
           rat_line_rotate_negative_workspace_result_Z(ws, pv, lv, av)
*/
;

#endif
