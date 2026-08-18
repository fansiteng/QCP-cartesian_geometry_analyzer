#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_POLY_API_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_POLY_API_H

#include "int_array_def.h"
#include "rat_poly_def.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib */

/*@ Extern Coq (rat_poly_val :: *) */
/*@ Extern Coq (rat_poly_workspace_val :: *) */
/*@ Extern Coq (rat_poly_store_Z : Z -> rat_poly_val -> Assertion)
               (rat_poly_store_undef_Z : Z -> Assertion)
               (rat_poly_workspace_store_Z : Z -> rat_poly_workspace_val -> Assertion)
               (rat_poly_workspace_undef_Z : Z -> Assertion)
               (rat_poly_add_val_Z : rat_poly_val -> rat_poly_val -> rat_poly_val)
               (rat_poly_sub_val_Z : rat_poly_val -> rat_poly_val -> rat_poly_val)
               (rat_poly_mul_val_Z : rat_poly_val -> rat_poly_val -> rat_poly_val)
               (rat_poly_div_val_Z : rat_poly_val -> rat_poly_val -> rat_poly_val)
               (rat_poly_square_val_Z : rat_poly_val -> rat_poly_val)
               (rat_poly_neg_val_Z : rat_poly_val -> rat_poly_val)
               (rat_poly_copy_val_Z : rat_poly_val -> rat_poly_val)
               (rat_poly_from_arrays_val_Z : list Z -> list Z -> rat_poly_val)
               (rat_poly_add_workspace_result_Z : Z -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_add_workspace_val_Z : rat_poly_workspace_val -> rat_poly_val -> rat_poly_val -> rat_poly_workspace_val)
               (rat_poly_sub_workspace_result_Z : Z -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_sub_workspace_val_Z : rat_poly_workspace_val -> rat_poly_val -> rat_poly_val -> rat_poly_workspace_val)
               (rat_poly_eq_workspace_result_Z : Z -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_eq_workspace_val_Z : rat_poly_workspace_val -> rat_poly_val -> rat_poly_val -> rat_poly_workspace_val)
               (rat_poly_add_guard_Z : rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_sub_guard_Z : rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_mul_guard_Z : rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_div_guard_Z : rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_square_guard_Z : rat_poly_val -> Prop)
               (rat_poly_neg_guard_Z : rat_poly_val -> Prop)
               (rat_poly_from_arrays_guard_Z : list Z -> list Z -> Prop)
               (rat_poly_eq_guard_Z : rat_poly_val -> rat_poly_val -> Prop)
               (poly_nonzero_Z : list Z -> Prop)
               (rat_poly_add_spec_R : rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_sub_spec_R : rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_mul_spec_R : rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_div_spec_R : rat_poly_val -> rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_square_spec_R : rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_neg_spec_R : rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_copy_spec_R : rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_zero_spec_R : rat_poly_val -> Prop)
               (rat_poly_eq_spec_R : rat_poly_val -> rat_poly_val -> Prop)
               (rat_poly_from_arrays_spec_Z : list Z -> list Z -> rat_poly_val -> Prop)
               (rat_poly_is_zero_spec_R : rat_poly_val -> Z -> Prop)
               (rat_poly_eq_result_spec_R : rat_poly_val -> rat_poly_val -> Z -> Prop)
 */

void rat_poly_copy(struct rat_poly *out, struct rat_poly *a)
/*@ With (av : rat_poly_val)
    Require rat_poly_store_Z(a, av) *
            rat_poly_store_undef_Z(out)
    Ensure rat_poly_copy_spec_R(av, rat_poly_copy_val_Z(av)) &&
           rat_poly_store_Z(a, av) *
           rat_poly_store_Z(out, rat_poly_copy_val_Z(av))
*/
;

void rat_poly_from_arrays(struct rat_poly *out,
                          int *num, int n_num,
                          int *den, int n_den)
/*@ With numv denv
    Require rat_poly_from_arrays_guard_Z(numv, denv) &&
            n_num == Zlength(numv) &&
            n_den == Zlength(denv) &&
            IntArray::full(num, Zlength(numv), numv) *
            IntArray::full(den, Zlength(denv), denv) *
            rat_poly_store_undef_Z(out)
    Ensure rat_poly_from_arrays_spec_Z(numv, denv, rat_poly_from_arrays_val_Z(numv, denv)) &&
           IntArray::full(num, Zlength(numv), numv) *
           IntArray::full(den, Zlength(denv), denv) *
           rat_poly_store_Z(out, rat_poly_from_arrays_val_Z(numv, denv))
*/
;

void rat_poly_add(struct rat_poly_binary_workspace *ws,
                  struct rat_poly *out,
                  struct rat_poly *a,
                  struct rat_poly *b)
/*@ With (av : rat_poly_val) (bv : rat_poly_val)
    Require rat_poly_add_guard_Z(av, bv) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_Z(b, bv) *
            rat_poly_store_undef_Z(out) *
            rat_poly_workspace_undef_Z(ws)
    Ensure rat_poly_add_spec_R(av, bv, rat_poly_add_val_Z(av, bv)) &&
           rat_poly_store_Z(a, av) *
           rat_poly_store_Z(b, bv) *
           rat_poly_store_Z(out, rat_poly_add_val_Z(av, bv)) *
           rat_poly_add_workspace_result_Z(ws, av, bv)
*/
;

void rat_poly_sub(struct rat_poly_binary_workspace *ws,
                  struct rat_poly *out,
                  struct rat_poly *a,
                  struct rat_poly *b)
/*@ With (av : rat_poly_val) (bv : rat_poly_val)
    Require rat_poly_sub_guard_Z(av, bv) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_Z(b, bv) *
            rat_poly_store_undef_Z(out) *
            rat_poly_workspace_undef_Z(ws)
    Ensure rat_poly_sub_spec_R(av, bv, rat_poly_sub_val_Z(av, bv)) &&
           rat_poly_store_Z(a, av) *
           rat_poly_store_Z(b, bv) *
           rat_poly_store_Z(out, rat_poly_sub_val_Z(av, bv)) *
           rat_poly_sub_workspace_result_Z(ws, av, bv)
*/
;

void rat_poly_mul(struct rat_poly *out,
                  struct rat_poly *a,
                  struct rat_poly *b)
/*@ With (av : rat_poly_val) (bv : rat_poly_val)
    Require rat_poly_mul_guard_Z(av, bv) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_Z(b, bv) *
            rat_poly_store_undef_Z(out)
    Ensure rat_poly_mul_spec_R(av, bv, rat_poly_mul_val_Z(av, bv)) &&
           rat_poly_store_Z(a, av) *
           rat_poly_store_Z(b, bv) *
           rat_poly_store_Z(out, rat_poly_mul_val_Z(av, bv))
*/
;

void rat_poly_div(struct rat_poly *out,
                  struct rat_poly *a,
                  struct rat_poly *b)
/*@ With (av : rat_poly_val) (bv : rat_poly_val)
    Require rat_poly_div_guard_Z(av, bv) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_Z(b, bv) *
            rat_poly_store_undef_Z(out)
    Ensure rat_poly_div_spec_R(av, bv, rat_poly_div_val_Z(av, bv)) &&
           rat_poly_store_Z(a, av) *
           rat_poly_store_Z(b, bv) *
           rat_poly_store_Z(out, rat_poly_div_val_Z(av, bv))
*/
;

void rat_poly_square(struct rat_poly *out, struct rat_poly *a)
/*@ With (av : rat_poly_val)
    Require rat_poly_square_guard_Z(av) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_undef_Z(out)
    Ensure rat_poly_square_spec_R(av, rat_poly_square_val_Z(av)) &&
           rat_poly_store_Z(a, av) *
           rat_poly_store_Z(out, rat_poly_square_val_Z(av))
*/
;

void rat_poly_neg(struct rat_poly *out, struct rat_poly *a)
/*@ With (av : rat_poly_val)
    Require rat_poly_neg_guard_Z(av) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_undef_Z(out)
    Ensure rat_poly_neg_spec_R(av, rat_poly_neg_val_Z(av)) &&
           rat_poly_store_Z(a, av) *
           rat_poly_store_Z(out, rat_poly_neg_val_Z(av))
*/
;

int rat_poly_is_zero(struct rat_poly *a)
/*@ With (av : rat_poly_val)
    Require rat_poly_store_Z(a, av)
    Ensure rat_poly_store_Z(a, av) &&
           rat_poly_is_zero_spec_R(av, __return)
*/
;

int rat_poly_eq(struct rat_poly_binary_workspace *ws,
                struct rat_poly *a,
                struct rat_poly *b)
/*@ With (av : rat_poly_val) (bv : rat_poly_val)
    Require rat_poly_eq_guard_Z(av, bv) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_Z(b, bv) *
            rat_poly_workspace_undef_Z(ws)
    Ensure rat_poly_store_Z(a, av) *
           rat_poly_store_Z(b, bv) *
           rat_poly_eq_workspace_result_Z(ws, av, bv) &&
           rat_poly_eq_result_spec_R(av, bv, __return)
*/
;

#endif
