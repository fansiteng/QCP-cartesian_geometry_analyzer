#ifndef CARTESIAN_GEOMETRY_ANALYZER_RAT_POLY_ABS_API_H
#define CARTESIAN_GEOMETRY_ANALYZER_RAT_POLY_ABS_API_H

#include "int_array_def.h"
#include "rat_poly_def.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib */

/*@ Extern Coq (rat_poly_val :: *) */
/*@ Extern Coq (rat_poly_workspace_val :: *) */
/*@ Extern Coq (rat_poly_store_Z : Z -> rat_poly_val -> Assertion)
               (rat_poly_workspace_store_Z : Z -> rat_poly_workspace_val -> Assertion)
               (rat_poly_add_workspace_Z : Z -> rat_poly_workspace_val -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_sub_workspace_Z : Z -> rat_poly_workspace_val -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_eq_workspace_Z : Z -> rat_poly_workspace_val -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_add_output_Z : Z -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_sub_output_Z : Z -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_mul_output_Z : Z -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_div_output_Z : Z -> rat_poly_val -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_square_output_Z : Z -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_neg_output_Z : Z -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_copy_output_Z : Z -> rat_poly_val -> rat_poly_val -> Assertion)
               (rat_poly_from_arrays_output_Z : Z -> rat_poly_val -> list Z -> list Z -> Assertion)
               (rat_poly_add_val_Z : rat_poly_val -> rat_poly_val -> rat_poly_val)
               (rat_poly_sub_val_Z : rat_poly_val -> rat_poly_val -> rat_poly_val)
               (rat_poly_mul_val_Z : rat_poly_val -> rat_poly_val -> rat_poly_val)
               (rat_poly_div_val_Z : rat_poly_val -> rat_poly_val -> rat_poly_val)
               (rat_poly_square_val_Z : rat_poly_val -> rat_poly_val)
               (rat_poly_neg_val_Z : rat_poly_val -> rat_poly_val)
               (rat_poly_copy_val_Z : rat_poly_val -> rat_poly_val)
               (rat_poly_from_arrays_val_Z : list Z -> list Z -> rat_poly_val)
               (rat_poly_add_workspace_val_Z : rat_poly_workspace_val -> rat_poly_val -> rat_poly_val -> rat_poly_workspace_val)
               (rat_poly_sub_workspace_val_Z : rat_poly_workspace_val -> rat_poly_val -> rat_poly_val -> rat_poly_workspace_val)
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

#endif
