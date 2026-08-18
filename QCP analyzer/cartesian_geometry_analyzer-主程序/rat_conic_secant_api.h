#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_CONIC_SECANT_API_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_CONIC_SECANT_API_H

#include "rat_conic_secant_def.h"
#include "rat_poly_api.h"

/*@ Import Coq Require Import
      SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_conic_secant_abs_lib */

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
    (rat_conic_secant_second_point_val_Z :
       rat_conic_val -> rat_point_val -> rat_point_val ->
       rat_poly_val -> rat_point_val)
    (rat_conic_secant_second_point_guard_Z :
       rat_conic_val -> rat_point_val -> rat_point_val ->
       rat_poly_val -> Prop)
    (rat_conic_secant_second_point_spec_R :
       rat_conic_val -> rat_point_val -> rat_point_val ->
       rat_poly_val -> rat_point_val -> Prop)
    (rat_conic_secant_workspace_undef_Z : Z -> Assertion)
    (rat_conic_secant_second_point_result_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_conic_val -> rat_point_val -> rat_point_val ->
       rat_poly_val -> rat_point_val -> Assertion)
    (rat_parabola_secant_second_point_val_Z :
       rat_parabola_val -> rat_point_val -> rat_point_val ->
       rat_poly_val -> rat_point_val)
    (rat_parabola_secant_second_point_guard_Z :
       rat_parabola_val -> rat_point_val -> rat_point_val ->
       rat_poly_val -> Prop)
    (rat_parabola_secant_second_point_spec_R :
       rat_parabola_val -> rat_point_val -> rat_point_val ->
       rat_poly_val -> rat_point_val -> Prop)
    (rat_parabola_secant_workspace_undef_Z : Z -> Assertion)
    (rat_parabola_secant_second_point_result_Z :
       Z -> Z -> Z -> Z -> Z -> Z ->
       rat_parabola_val -> rat_point_val -> rat_point_val ->
       rat_poly_val -> rat_point_val -> Assertion)
*/

void rat_conic_secant_second_point(struct rat_conic_secant_workspace *ws,
                                   struct rat_point *out,
                                   struct rat_conic *conic,
                                   struct rat_point *curve_point,
                                   struct rat_point *given_point,
                                   struct rat_poly *two)
/*@ With cv curvev givenv twov
    Require rat_conic_secant_second_point_guard_Z(cv, curvev, givenv, twov) &&
            rat_conic_store_Z(conic, cv) *
            rat_point_store_Z(curve_point, curvev) *
            rat_point_store_Z(given_point, givenv) *
            rat_poly_store_Z(two, twov) *
            rat_point_store_undef_Z(out) *
            rat_conic_secant_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_conic_secant_second_point_spec_R(cv, curvev, givenv, twov, rv) &&
             rat_conic_secant_second_point_result_Z(ws, out, conic, curve_point, given_point, two,
                                                    cv, curvev, givenv, twov, rv)
*/
;

void rat_parabola_secant_second_point(struct rat_parabola_secant_workspace *ws,
                                      struct rat_point *out,
                                      struct rat_parabola *p,
                                      struct rat_point *curve_point,
                                      struct rat_point *given_point,
                                      struct rat_poly *two)
/*@ With pv curvev givenv twov
    Require rat_parabola_secant_second_point_guard_Z(pv, curvev, givenv, twov) &&
            rat_parabola_store_Z(p, pv) *
            rat_point_store_Z(curve_point, curvev) *
            rat_point_store_Z(given_point, givenv) *
            rat_poly_store_Z(two, twov) *
            rat_point_store_undef_Z(out) *
            rat_parabola_secant_workspace_undef_Z(ws)
    Ensure exists rv,
             rat_parabola_secant_second_point_spec_R(pv, curvev, givenv, twov, rv) &&
             rat_parabola_secant_second_point_result_Z(ws, out, p, curve_point, given_point, two,
                                                       pv, curvev, givenv, twov, rv)
*/
;

#endif
