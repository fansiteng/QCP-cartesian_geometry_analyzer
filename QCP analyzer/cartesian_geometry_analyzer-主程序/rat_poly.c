#include "rat_poly_def.h"
#include "poly_core_api.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib */

/*@ Extern Coq (rat_poly_val :: *) */
/*@ Extern Coq (rat_poly_workspace_val :: *) */
/*@ Extern Coq (rpv_num : rat_poly_val -> list Z)
               (rpv_den : rat_poly_val -> list Z)
               (rpw_tmp1 : rat_poly_workspace_val -> list Z)
               (rpw_tmp2 : rat_poly_workspace_val -> list Z)
               (rpw_tmp3 : rat_poly_workspace_val -> list Z) */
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

/*@ include strategies "rat_poly.strategies" */

void rat_poly_copy(struct rat_poly *out, struct rat_poly *a)
/*@ With (av : rat_poly_val)
    Require rat_poly_store_Z(a, av) *
            rat_poly_store_undef_Z(out)
    Ensure exists rv,
             rat_poly_copy_spec_R(av, rv) &&
             rat_poly_store_Z(a, av) *
             rat_poly_store_Z(out, rv)
*/
{
  poly_copy(&(out->num), &(a->num));
  poly_copy(&(out->den), &(a->den));
}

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
{
  poly_from_array(&(out->num), num, n_num);
  poly_from_array(&(out->den), den, n_den);
}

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
    Ensure exists rv,
             rat_poly_add_spec_R(av, bv, rv) &&
             rat_poly_store_Z(a, av) *
             rat_poly_store_Z(b, bv) *
             rat_poly_store_Z(out, rv) *
             rat_poly_add_workspace_result_Z(ws, av, bv)
*/
{
  poly_mul(&(ws->tmp1), &(a->num), &(b->den));
  poly_mul(&(ws->tmp2), &(b->num), &(a->den));
  poly_add(&(out->num), &(ws->tmp1), &(ws->tmp2));
  poly_mul(&(out->den), &(a->den), &(b->den));
}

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
    Ensure exists rv,
             rat_poly_sub_spec_R(av, bv, rv) &&
             rat_poly_store_Z(a, av) *
             rat_poly_store_Z(b, bv) *
             rat_poly_store_Z(out, rv) *
             rat_poly_sub_workspace_result_Z(ws, av, bv)
*/
{
  poly_mul(&(ws->tmp1), &(a->num), &(b->den));
  poly_mul(&(ws->tmp2), &(b->num), &(a->den));
  poly_sub(&(out->num), &(ws->tmp1), &(ws->tmp2));
  poly_mul(&(out->den), &(a->den), &(b->den));
}

void rat_poly_mul(struct rat_poly *out,
                  struct rat_poly *a,
                  struct rat_poly *b)
/*@ With (av : rat_poly_val) (bv : rat_poly_val)
    Require rat_poly_mul_guard_Z(av, bv) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_Z(b, bv) *
            rat_poly_store_undef_Z(out)
    Ensure exists rv,
             rat_poly_mul_spec_R(av, bv, rv) &&
             rat_poly_store_Z(a, av) *
             rat_poly_store_Z(b, bv) *
             rat_poly_store_Z(out, rv)
*/
{
  poly_mul(&(out->num), &(a->num), &(b->num));
  poly_mul(&(out->den), &(a->den), &(b->den));
}

void rat_poly_div(struct rat_poly *out,
                  struct rat_poly *a,
                  struct rat_poly *b)
/*@ With (av : rat_poly_val) (bv : rat_poly_val)
    Require rat_poly_div_guard_Z(av, bv) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_Z(b, bv) *
            rat_poly_store_undef_Z(out)
    Ensure exists rv,
             rat_poly_div_spec_R(av, bv, rv) &&
             rat_poly_store_Z(a, av) *
             rat_poly_store_Z(b, bv) *
             rat_poly_store_Z(out, rv)
*/
{
  poly_mul(&(out->num), &(a->num), &(b->den));
  poly_mul(&(out->den), &(a->den), &(b->num));
}

void rat_poly_square(struct rat_poly *out, struct rat_poly *a)
/*@ With (av : rat_poly_val)
    Require rat_poly_square_guard_Z(av) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_undef_Z(out)
    Ensure exists rv,
             rat_poly_square_spec_R(av, rv) &&
             rat_poly_store_Z(a, av) *
             rat_poly_store_Z(out, rv)
*/
{
  poly_square(&(out->num), &(a->num));
  poly_square(&(out->den), &(a->den));
}

void rat_poly_neg(struct rat_poly *out, struct rat_poly *a)
/*@ With (av : rat_poly_val)
    Require rat_poly_neg_guard_Z(av) &&
            rat_poly_store_Z(a, av) *
            rat_poly_store_undef_Z(out)
    Ensure exists rv,
             rat_poly_neg_spec_R(av, rv) &&
             rat_poly_store_Z(a, av) *
             rat_poly_store_Z(out, rv)
*/
{
  poly_neg(&(out->num), &(a->num));
  poly_copy(&(out->den), &(a->den));
}

int rat_poly_is_zero(struct rat_poly *a)
/*@ With (av : rat_poly_val)
    Require rat_poly_store_Z(a, av)
    Ensure rat_poly_store_Z(a, av) &&
           rat_poly_is_zero_spec_R(av, __return)
*/
{
  return poly_is_zero(&(a->num));
}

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
{
  poly_mul(&(ws->tmp1), &(a->num), &(b->den));
  poly_mul(&(ws->tmp2), &(b->num), &(a->den));
  return poly_eq(&(ws->tmp1), &(ws->tmp2));
}
