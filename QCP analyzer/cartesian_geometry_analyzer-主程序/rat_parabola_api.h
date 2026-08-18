#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_PARABOLA_API_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_PARABOLA_API_H

#include "rat_parabola_def.h"
#include "rat_poly_api.h"

/*@ Import Coq Require Import
      SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_parabola_abs_lib */

/*@ Extern Coq (rat_point_val :: *) */
/*@ Extern Coq (rat_conic_val :: *) */
/*@ Extern Coq (rat_parabola_val :: *) */
/*@ Extern Coq
    (rpt_x : rat_point_val -> rat_poly_val)
    (rpt_y : rat_point_val -> rat_poly_val)
    (recv_A : rat_conic_val -> rat_poly_val)
    (recv_B : rat_conic_val -> rat_poly_val)
    (recv_C : rat_conic_val -> rat_poly_val)
    (recv_D : rat_conic_val -> rat_poly_val)
    (recv_E : rat_conic_val -> rat_poly_val)
    (recv_F : rat_conic_val -> rat_poly_val)
    (rat_point_store_Z : Z -> rat_point_val -> Assertion)
    (rat_point_store_undef_Z : Z -> Assertion)
    (rat_conic_store_Z : Z -> rat_conic_val -> Assertion)
    (rat_conic_store_undef_Z : Z -> Assertion)
    (rpv_vertex : rat_parabola_val -> rat_point_val)
    (rpv_axial_scale : rat_parabola_val -> rat_poly_val)
    (rpv_lateral_scale : rat_parabola_val -> rat_poly_val)
    (rpv_dir_x : rat_parabola_val -> rat_poly_val)
    (rpv_dir_y : rat_parabola_val -> rat_poly_val)
    (rat_parabola_store_Z : Z -> rat_parabola_val -> Assertion)
    (rat_parabola_store_undef_Z : Z -> Assertion)
    (rat_parabola_from_coeffs_val_Z :
       rat_point_val -> rat_poly_val -> rat_poly_val ->
       rat_poly_val -> rat_poly_val -> rat_parabola_val)
    (rat_parabola_from_coeffs_spec_Z :
       rat_point_val -> rat_poly_val -> rat_poly_val ->
       rat_poly_val -> rat_poly_val -> rat_parabola_val -> Prop)
    (rat_parabola_param_point_val_Z :
       rat_parabola_val -> rat_poly_val -> rat_point_val)
    (rat_parabola_param_point_guard_Z :
       rat_parabola_val -> rat_poly_val -> Prop)
    (rat_parabola_param_point_spec_R :
       rat_parabola_val -> rat_poly_val -> rat_point_val -> Prop)
    (rat_parabola_param_workspace_undef_Z : Z -> Assertion)
    (rat_parabola_param_result_Z :
       Z -> Z -> Z -> Z -> rat_parabola_val -> rat_poly_val ->
       rat_point_val -> Assertion)
    (rat_parabola_conic_coeffs_val_Z :
       rat_parabola_val -> rat_poly_val -> rat_poly_val -> rat_conic_val)
    (rat_parabola_conic_coeffs_guard_Z :
       rat_parabola_val -> rat_poly_val -> rat_poly_val -> Prop)
    (rat_parabola_conic_coeffs_spec_R :
       rat_parabola_val -> rat_poly_val -> rat_poly_val -> rat_conic_val -> Prop)
    (rat_parabola_conic_workspace_undef_Z : Z -> Assertion)
    (rat_parabola_conic_coeffs_result_Z :
       Z -> Z -> Z -> Z -> Z ->
       rat_parabola_val -> rat_poly_val -> rat_poly_val ->
       rat_conic_val -> Assertion)
*/

void rat_parabola_from_coeffs(struct rat_parabola *out,
                              struct rat_point *vertex,
                              struct rat_poly *axial_scale,
                              struct rat_poly *lateral_scale,
                              struct rat_poly *dir_x,
                              struct rat_poly *dir_y)
/*@ With vv av lv dxv dyv
    Require rat_point_store_Z(vertex, vv) *
            rat_poly_store_Z(axial_scale, av) *
            rat_poly_store_Z(lateral_scale, lv) *
            rat_poly_store_Z(dir_x, dxv) *
            rat_poly_store_Z(dir_y, dyv) *
            rat_parabola_store_undef_Z(out)
    Ensure exists outv,
             rat_parabola_from_coeffs_spec_Z(vv, av, lv, dxv, dyv, outv) &&
             rat_point_store_Z(vertex, vv) *
             rat_poly_store_Z(axial_scale, av) *
             rat_poly_store_Z(lateral_scale, lv) *
             rat_poly_store_Z(dir_x, dxv) *
             rat_poly_store_Z(dir_y, dyv) *
             rat_parabola_store_Z(out, outv)
*/
;

void rat_parabola_param_point(struct rat_parabola_param_workspace *ws,
                              struct rat_point *out,
                              struct rat_parabola *p,
                              struct rat_poly *t)
/*@ With pv tv
    Require rat_parabola_param_point_guard_Z(pv, tv) &&
            rat_parabola_store_Z(p, pv) *
            rat_poly_store_Z(t, tv) *
            rat_point_store_undef_Z(out) *
            rat_parabola_param_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_parabola_param_point_spec_R(pv, tv, rv) &&
             rat_parabola_param_result_Z(ws, out, p, t, pv, tv, rv)
*/
;

void rat_parabola_conic_coeffs(struct rat_parabola_conic_coeffs_workspace *ws,
                               struct rat_conic *out,
                               struct rat_parabola *p,
                               struct rat_poly *zero,
                               struct rat_poly *two)
/*@ With pv zerov twov
    Require rat_parabola_conic_coeffs_guard_Z(pv, zerov, twov) &&
            rat_parabola_store_Z(p, pv) *
            rat_poly_store_Z(zero, zerov) *
            rat_poly_store_Z(two, twov) *
            rat_conic_store_undef_Z(out) *
            rat_parabola_conic_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_parabola_conic_coeffs_spec_R(pv, zerov, twov, rv) &&
             rat_parabola_conic_coeffs_result_Z(ws, out, p, zero, two, pv, zerov, twov, rv)
*/
;

#endif
