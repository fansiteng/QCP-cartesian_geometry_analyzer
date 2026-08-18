Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_arith_pure.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_core_abs_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
Require Import rat_poly_strategy_goal.
Require Import rat_poly_strategy_proof.

(*----- Function rat_poly_copy -----*)

Definition rat_poly_copy_return_wit_1 := 
(
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_copy_spec_R (rpv_den (av)) (poly_copy_val_Z ((rpv_den (av)))) )) (PreH2 : (poly_copy_spec_R (rpv_num (av)) (poly_copy_val_Z ((rpv_num (av)))) )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_copy_val_Z ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_copy_val_Z ((rpv_num (av)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_copy_spec_R av rv ) ”
  &&  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z out_pre rv )
) \/
(
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_copy_spec_R (rpv_den (av)) (poly_copy_val_Z ((rpv_den (av)))) )) (PreH2 : (poly_copy_spec_R (rpv_num (av)) (poly_copy_val_Z ((rpv_num (av)))) )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_copy_val_Z ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_copy_val_Z ((rpv_num (av)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_copy_spec_R av rv ) ”
  &&  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (rpv_den (rv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (rpv_num (rv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
).

Definition rat_poly_copy_partial_solve_wit_1 := 
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) ,
  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "num") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
.

Definition rat_poly_copy_partial_solve_wit_2 := 
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_copy_spec_R (rpv_num (av)) (poly_copy_val_Z ((rpv_num (av)))) )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_copy_val_Z ((rpv_num (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
|--
  “ (poly_copy_spec_R (rpv_num (av)) (poly_copy_val_Z ((rpv_num (av)))) ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_copy_val_Z ((rpv_num (av)))) )
.

(*----- Function rat_poly_from_arrays -----*)

Definition rat_poly_from_arrays_return_wit_1 := 
(
forall (n_den_pre: Z) (den_pre: Z) (n_num_pre: Z) (num_pre: Z) (out_pre: Z) (denv: (@list Z)) (numv: (@list Z)) (PreH1 : (poly_from_array_spec_Z denv (poly_from_array_val_Z (denv)) )) (PreH2 : (poly_from_array_spec_Z numv (poly_from_array_val_Z (numv)) )) (PreH3 : (rat_poly_from_arrays_guard_Z numv denv )) (PreH4 : (n_num_pre = (Zlength (numv)))) (PreH5 : (n_den_pre = (Zlength (denv)))) ,
  (IntArray.full den_pre (Zlength (denv)) denv )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_from_array_val_Z (denv)) )
  **  (IntArray.full num_pre (Zlength (numv)) numv )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_from_array_val_Z (numv)) )
|--
  “ (rat_poly_from_arrays_spec_Z numv denv (rat_poly_from_arrays_val_Z (numv) (denv)) ) ”
  &&  (IntArray.full num_pre (Zlength (numv)) numv )
  **  (IntArray.full den_pre (Zlength (denv)) denv )
  **  (rat_poly_store_Z out_pre (rat_poly_from_arrays_val_Z (numv) (denv)) )
) \/
(
forall (n_den_pre: Z) (n_num_pre: Z) (out_pre: Z) (denv: (@list Z)) (numv: (@list Z)) (PreH1 : (poly_from_array_spec_Z denv (poly_from_array_val_Z (denv)) )) (PreH2 : (poly_from_array_spec_Z numv (poly_from_array_val_Z (numv)) )) (PreH3 : (rat_poly_from_arrays_guard_Z numv denv )) (PreH4 : (n_num_pre = (Zlength (numv)))) (PreH5 : (n_den_pre = (Zlength (denv)))) ,
  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_from_array_val_Z (denv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_from_array_val_Z (numv)) )
|--
  “ (rat_poly_from_arrays_spec_Z numv denv (rat_poly_from_arrays_val_Z (numv) (denv)) ) ”
  &&  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (rpv_den ((rat_poly_from_arrays_val_Z (numv) (denv)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (rpv_num ((rat_poly_from_arrays_val_Z (numv) (denv)))) )
).

Definition rat_poly_from_arrays_return_wit_1_split_goal_1 := 
forall (n_den_pre: Z) (n_num_pre: Z) (out_pre: Z) (denv: (@list Z)) (numv: (@list Z)) (PreH1 : (poly_from_array_spec_Z denv (poly_from_array_val_Z (denv)) )) (PreH2 : (poly_from_array_spec_Z numv (poly_from_array_val_Z (numv)) )) (PreH3 : (rat_poly_from_arrays_guard_Z numv denv )) (PreH4 : (n_num_pre = (Zlength (numv)))) (PreH5 : (n_den_pre = (Zlength (denv)))) ,
  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_from_array_val_Z (denv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_from_array_val_Z (numv)) )
|--
  “ (rat_poly_from_arrays_spec_Z numv denv (rat_poly_from_arrays_val_Z (numv) (denv)) ) ”
.

Definition rat_poly_from_arrays_return_wit_1_split_goal_spatial := 
forall (n_den_pre: Z) (n_num_pre: Z) (out_pre: Z) (denv: (@list Z)) (numv: (@list Z)) (PreH1 : (poly_from_array_spec_Z denv (poly_from_array_val_Z (denv)) )) (PreH2 : (poly_from_array_spec_Z numv (poly_from_array_val_Z (numv)) )) (PreH3 : (rat_poly_from_arrays_guard_Z numv denv )) (PreH4 : (n_num_pre = (Zlength (numv)))) (PreH5 : (n_den_pre = (Zlength (denv)))) ,
  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_from_array_val_Z (denv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_from_array_val_Z (numv)) )
|--
  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (rpv_den ((rat_poly_from_arrays_val_Z (numv) (denv)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (rpv_num ((rat_poly_from_arrays_val_Z (numv) (denv)))) )
.

Definition rat_poly_from_arrays_partial_solve_wit_1_pure := 
forall (n_den_pre: Z) (den_pre: Z) (n_num_pre: Z) (num_pre: Z) (out_pre: Z) (denv: (@list Z)) (numv: (@list Z)) (PreH1 : (rat_poly_from_arrays_guard_Z numv denv )) (PreH2 : (n_num_pre = (Zlength (numv)))) (PreH3 : (n_den_pre = (Zlength (denv)))) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n_num" ) )) # Int  |-> n_num_pre)
  **  ((( &( "den" ) )) # Ptr  |-> den_pre)
  **  ((( &( "n_den" ) )) # Int  |-> n_den_pre)
  **  (IntArray.full num_pre (Zlength (numv)) numv )
  **  (IntArray.full den_pre (Zlength (denv)) denv )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (n_num_pre = (Zlength (numv))) ” 
  &&  “ (poly_from_array_guard_Z numv ) ”
.

Definition rat_poly_from_arrays_partial_solve_wit_1_aux := 
forall (n_den_pre: Z) (den_pre: Z) (n_num_pre: Z) (num_pre: Z) (out_pre: Z) (denv: (@list Z)) (numv: (@list Z)) (PreH1 : (rat_poly_from_arrays_guard_Z numv denv )) (PreH2 : (n_num_pre = (Zlength (numv)))) (PreH3 : (n_den_pre = (Zlength (denv)))) ,
  (IntArray.full num_pre (Zlength (numv)) numv )
  **  (IntArray.full den_pre (Zlength (denv)) denv )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (n_num_pre = (Zlength (numv))) ” 
  &&  “ (poly_from_array_guard_Z numv ) ” 
  &&  “ (rat_poly_from_arrays_guard_Z numv denv ) ” 
  &&  “ (n_num_pre = (Zlength (numv))) ” 
  &&  “ (n_den_pre = (Zlength (denv))) ”
  &&  (IntArray.full num_pre (Zlength (numv)) numv )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "num") )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (IntArray.full den_pre (Zlength (denv)) denv )
.

Definition rat_poly_from_arrays_partial_solve_wit_1 := rat_poly_from_arrays_partial_solve_wit_1_pure -> rat_poly_from_arrays_partial_solve_wit_1_aux.

Definition rat_poly_from_arrays_partial_solve_wit_2_pure := 
forall (n_den_pre: Z) (den_pre: Z) (n_num_pre: Z) (num_pre: Z) (out_pre: Z) (denv: (@list Z)) (numv: (@list Z)) (PreH1 : (poly_from_array_spec_Z numv (poly_from_array_val_Z (numv)) )) (PreH2 : (rat_poly_from_arrays_guard_Z numv denv )) (PreH3 : (n_num_pre = (Zlength (numv)))) (PreH4 : (n_den_pre = (Zlength (denv)))) ,
  (IntArray.full num_pre (Zlength (numv)) numv )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_from_array_val_Z (numv)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n_num" ) )) # Int  |-> n_num_pre)
  **  ((( &( "den" ) )) # Ptr  |-> den_pre)
  **  ((( &( "n_den" ) )) # Int  |-> n_den_pre)
  **  (IntArray.full den_pre (Zlength (denv)) denv )
|--
  “ (n_den_pre = (Zlength (denv))) ” 
  &&  “ (poly_from_array_guard_Z denv ) ”
.

Definition rat_poly_from_arrays_partial_solve_wit_2_aux := 
forall (n_den_pre: Z) (den_pre: Z) (n_num_pre: Z) (num_pre: Z) (out_pre: Z) (denv: (@list Z)) (numv: (@list Z)) (PreH1 : (poly_from_array_spec_Z numv (poly_from_array_val_Z (numv)) )) (PreH2 : (rat_poly_from_arrays_guard_Z numv denv )) (PreH3 : (n_num_pre = (Zlength (numv)))) (PreH4 : (n_den_pre = (Zlength (denv)))) ,
  (IntArray.full num_pre (Zlength (numv)) numv )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_from_array_val_Z (numv)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (IntArray.full den_pre (Zlength (denv)) denv )
|--
  “ (n_den_pre = (Zlength (denv))) ” 
  &&  “ (poly_from_array_guard_Z denv ) ” 
  &&  “ (poly_from_array_spec_Z numv (poly_from_array_val_Z (numv)) ) ” 
  &&  “ (rat_poly_from_arrays_guard_Z numv denv ) ” 
  &&  “ (n_num_pre = (Zlength (numv))) ” 
  &&  “ (n_den_pre = (Zlength (denv))) ”
  &&  (IntArray.full den_pre (Zlength (denv)) denv )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (IntArray.full num_pre (Zlength (numv)) numv )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_from_array_val_Z (numv)) )
.

Definition rat_poly_from_arrays_partial_solve_wit_2 := rat_poly_from_arrays_partial_solve_wit_2_pure -> rat_poly_from_arrays_partial_solve_wit_2_aux.

(*----- Function rat_poly_add -----*)

Definition rat_poly_add_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_mul_val_Z ((rpv_den (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_add_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_add_spec_R av bv rv ) ”
  &&  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_Z out_pre rv )
  **  (rat_poly_add_workspace_result_Z ws_pre av bv )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_mul_val_Z ((rpv_den (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_add_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_add_spec_R av bv rv ) ”
  &&  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (rpv_den (rv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (rpv_num (rv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (rat_poly_add_workspace_result_Z ws_pre av bv )
).

Definition rat_poly_add_partial_solve_wit_1_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z ws_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_den (bv)) ) ”
.

Definition rat_poly_add_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z ws_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_den (bv)) ) ” 
  &&  “ (rat_poly_add_guard_Z av bv ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_poly_add_partial_solve_wit_1 := rat_poly_add_partial_solve_wit_1_pure -> rat_poly_add_partial_solve_wit_1_aux.

Definition rat_poly_add_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (bv)) (rpv_den (av)) ) ”
.

Definition rat_poly_add_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (bv)) (rpv_den (av)) ) ” 
  &&  “ (rat_poly_add_guard_Z av bv ) ”
  &&  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_poly_add_partial_solve_wit_2 := rat_poly_add_partial_solve_wit_2_pure -> rat_poly_add_partial_solve_wit_2_aux.

Definition rat_poly_add_partial_solve_wit_3_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_add_guard_Z (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) ) ”
.

Definition rat_poly_add_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_add_guard_Z (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) ) ” 
  &&  “ (rat_poly_add_guard_Z av bv ) ”
  &&  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "num") )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
.

Definition rat_poly_add_partial_solve_wit_3 := rat_poly_add_partial_solve_wit_3_pure -> rat_poly_add_partial_solve_wit_3_aux.

Definition rat_poly_add_partial_solve_wit_4_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_add_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (poly_mul_guard_Z (rpv_den (av)) (rpv_den (bv)) ) ”
.

Definition rat_poly_add_partial_solve_wit_4_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_add_guard_Z av bv )) ,
  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_add_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  “ (poly_mul_guard_Z (rpv_den (av)) (rpv_den (bv)) ) ” 
  &&  “ (rat_poly_add_guard_Z av bv ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_add_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
.

Definition rat_poly_add_partial_solve_wit_4 := rat_poly_add_partial_solve_wit_4_pure -> rat_poly_add_partial_solve_wit_4_aux.

(*----- Function rat_poly_sub -----*)

Definition rat_poly_sub_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_mul_val_Z ((rpv_den (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_sub_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_sub_spec_R av bv rv ) ”
  &&  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_Z out_pre rv )
  **  (rat_poly_sub_workspace_result_Z ws_pre av bv )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_mul_val_Z ((rpv_den (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_sub_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_sub_spec_R av bv rv ) ”
  &&  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (rpv_den (rv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (rpv_num (rv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (rat_poly_sub_workspace_result_Z ws_pre av bv )
).

Definition rat_poly_sub_partial_solve_wit_1_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z ws_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_den (bv)) ) ”
.

Definition rat_poly_sub_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z ws_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_den (bv)) ) ” 
  &&  “ (rat_poly_sub_guard_Z av bv ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_poly_sub_partial_solve_wit_1 := rat_poly_sub_partial_solve_wit_1_pure -> rat_poly_sub_partial_solve_wit_1_aux.

Definition rat_poly_sub_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (bv)) (rpv_den (av)) ) ”
.

Definition rat_poly_sub_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (bv)) (rpv_den (av)) ) ” 
  &&  “ (rat_poly_sub_guard_Z av bv ) ”
  &&  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_poly_sub_partial_solve_wit_2 := rat_poly_sub_partial_solve_wit_2_pure -> rat_poly_sub_partial_solve_wit_2_aux.

Definition rat_poly_sub_partial_solve_wit_3_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_sub_guard_Z (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) ) ”
.

Definition rat_poly_sub_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_sub_guard_Z (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) ) ” 
  &&  “ (rat_poly_sub_guard_Z av bv ) ”
  &&  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "num") )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
.

Definition rat_poly_sub_partial_solve_wit_3 := rat_poly_sub_partial_solve_wit_3_pure -> rat_poly_sub_partial_solve_wit_3_aux.

Definition rat_poly_sub_partial_solve_wit_4_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_sub_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (poly_mul_guard_Z (rpv_den (av)) (rpv_den (bv)) ) ”
.

Definition rat_poly_sub_partial_solve_wit_4_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_sub_guard_Z av bv )) ,
  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_sub_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  “ (poly_mul_guard_Z (rpv_den (av)) (rpv_den (bv)) ) ” 
  &&  “ (rat_poly_sub_guard_Z av bv ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_sub_val_Z ((poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv))))) ((poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
.

Definition rat_poly_sub_partial_solve_wit_4 := rat_poly_sub_partial_solve_wit_4_pure -> rat_poly_sub_partial_solve_wit_4_aux.

(*----- Function rat_poly_mul -----*)

Definition rat_poly_mul_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_mul_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_mul_val_Z ((rpv_den (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_num (bv)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_mul_spec_R av bv rv ) ”
  &&  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_Z out_pre rv )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_mul_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_mul_val_Z ((rpv_den (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_num (bv)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_mul_spec_R av bv rv ) ”
  &&  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (rpv_den (rv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (rpv_num (rv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
).

Definition rat_poly_mul_partial_solve_wit_1_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_mul_guard_Z av bv )) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_num (bv)) ) ”
.

Definition rat_poly_mul_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_mul_guard_Z av bv )) ,
  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_num (bv)) ) ” 
  &&  “ (rat_poly_mul_guard_Z av bv ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "num") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
.

Definition rat_poly_mul_partial_solve_wit_1 := rat_poly_mul_partial_solve_wit_1_pure -> rat_poly_mul_partial_solve_wit_1_aux.

Definition rat_poly_mul_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_mul_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_num (bv)))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (poly_mul_guard_Z (rpv_den (av)) (rpv_den (bv)) ) ”
.

Definition rat_poly_mul_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_mul_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_num (bv)))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
|--
  “ (poly_mul_guard_Z (rpv_den (av)) (rpv_den (bv)) ) ” 
  &&  “ (rat_poly_mul_guard_Z av bv ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_num (bv)))) )
.

Definition rat_poly_mul_partial_solve_wit_2 := rat_poly_mul_partial_solve_wit_2_pure -> rat_poly_mul_partial_solve_wit_2_aux.

(*----- Function rat_poly_div -----*)

Definition rat_poly_div_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_div_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_mul_val_Z ((rpv_den (av))) ((rpv_num (bv)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_div_spec_R av bv rv ) ”
  &&  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_Z out_pre rv )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_div_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_mul_val_Z ((rpv_den (av))) ((rpv_num (bv)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_div_spec_R av bv rv ) ”
  &&  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (rpv_den (rv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (rpv_num (rv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
).

Definition rat_poly_div_partial_solve_wit_1_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_div_guard_Z av bv )) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_den (bv)) ) ”
.

Definition rat_poly_div_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_div_guard_Z av bv )) ,
  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_den (bv)) ) ” 
  &&  “ (rat_poly_div_guard_Z av bv ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "num") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
.

Definition rat_poly_div_partial_solve_wit_1 := rat_poly_div_partial_solve_wit_1_pure -> rat_poly_div_partial_solve_wit_1_aux.

Definition rat_poly_div_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_div_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (poly_mul_guard_Z (rpv_den (av)) (rpv_num (bv)) ) ”
.

Definition rat_poly_div_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_div_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
|--
  “ (poly_mul_guard_Z (rpv_den (av)) (rpv_num (bv)) ) ” 
  &&  “ (rat_poly_div_guard_Z av bv ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
.

Definition rat_poly_div_partial_solve_wit_2 := rat_poly_div_partial_solve_wit_2_pure -> rat_poly_div_partial_solve_wit_2_aux.

(*----- Function rat_poly_square -----*)

Definition rat_poly_square_return_wit_1 := 
(
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_square_spec_R (rpv_den (av)) (poly_square_val_Z ((rpv_den (av)))) )) (PreH2 : (poly_square_spec_R (rpv_num (av)) (poly_square_val_Z ((rpv_num (av)))) )) (PreH3 : (rat_poly_square_guard_Z av )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_square_val_Z ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_square_val_Z ((rpv_num (av)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_square_spec_R av rv ) ”
  &&  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z out_pre rv )
) \/
(
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_square_spec_R (rpv_den (av)) (poly_square_val_Z ((rpv_den (av)))) )) (PreH2 : (poly_square_spec_R (rpv_num (av)) (poly_square_val_Z ((rpv_num (av)))) )) (PreH3 : (rat_poly_square_guard_Z av )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_square_val_Z ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_square_val_Z ((rpv_num (av)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_square_spec_R av rv ) ”
  &&  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (rpv_den (rv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (rpv_num (rv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
).

Definition rat_poly_square_partial_solve_wit_1_pure := 
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (rat_poly_square_guard_Z av )) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_square_guard_Z (rpv_num (av)) ) ”
.

Definition rat_poly_square_partial_solve_wit_1_aux := 
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (rat_poly_square_guard_Z av )) ,
  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_square_guard_Z (rpv_num (av)) ) ” 
  &&  “ (rat_poly_square_guard_Z av ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "num") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
.

Definition rat_poly_square_partial_solve_wit_1 := rat_poly_square_partial_solve_wit_1_pure -> rat_poly_square_partial_solve_wit_1_aux.

Definition rat_poly_square_partial_solve_wit_2_pure := 
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_square_spec_R (rpv_num (av)) (poly_square_val_Z ((rpv_num (av)))) )) (PreH2 : (rat_poly_square_guard_Z av )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_square_val_Z ((rpv_num (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  “ (poly_square_guard_Z (rpv_den (av)) ) ”
.

Definition rat_poly_square_partial_solve_wit_2_aux := 
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_square_spec_R (rpv_num (av)) (poly_square_val_Z ((rpv_num (av)))) )) (PreH2 : (rat_poly_square_guard_Z av )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_square_val_Z ((rpv_num (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
|--
  “ (poly_square_guard_Z (rpv_den (av)) ) ” 
  &&  “ (poly_square_spec_R (rpv_num (av)) (poly_square_val_Z ((rpv_num (av)))) ) ” 
  &&  “ (rat_poly_square_guard_Z av ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_square_val_Z ((rpv_num (av)))) )
.

Definition rat_poly_square_partial_solve_wit_2 := rat_poly_square_partial_solve_wit_2_pure -> rat_poly_square_partial_solve_wit_2_aux.

(*----- Function rat_poly_neg -----*)

Definition rat_poly_neg_return_wit_1 := 
(
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_copy_spec_R (rpv_den (av)) (poly_copy_val_Z ((rpv_den (av)))) )) (PreH2 : (poly_neg_spec_R (rpv_num (av)) (poly_neg_val_Z ((rpv_num (av)))) )) (PreH3 : (rat_poly_neg_guard_Z av )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_copy_val_Z ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_neg_val_Z ((rpv_num (av)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_neg_spec_R av rv ) ”
  &&  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z out_pre rv )
) \/
(
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_copy_spec_R (rpv_den (av)) (poly_copy_val_Z ((rpv_den (av)))) )) (PreH2 : (poly_neg_spec_R (rpv_num (av)) (poly_neg_val_Z ((rpv_num (av)))) )) (PreH3 : (rat_poly_neg_guard_Z av )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (poly_copy_val_Z ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_neg_val_Z ((rpv_num (av)))) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_poly_neg_spec_R av rv ) ”
  &&  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "den") (rpv_den (rv)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (rpv_num (rv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
).

Definition rat_poly_neg_partial_solve_wit_1_pure := 
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (rat_poly_neg_guard_Z av )) ,
  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_neg_guard_Z (rpv_num (av)) ) ”
.

Definition rat_poly_neg_partial_solve_wit_1_aux := 
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (rat_poly_neg_guard_Z av )) ,
  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (poly_neg_guard_Z (rpv_num (av)) ) ” 
  &&  “ (rat_poly_neg_guard_Z av ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "num") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
.

Definition rat_poly_neg_partial_solve_wit_1 := rat_poly_neg_partial_solve_wit_1_pure -> rat_poly_neg_partial_solve_wit_1_aux.

Definition rat_poly_neg_partial_solve_wit_2 := 
forall (a_pre: Z) (out_pre: Z) (av: rat_poly_val) (PreH1 : (poly_neg_spec_R (rpv_num (av)) (poly_neg_val_Z ((rpv_num (av)))) )) (PreH2 : (rat_poly_neg_guard_Z av )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_neg_val_Z ((rpv_num (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
|--
  “ (poly_neg_spec_R (rpv_num (av)) (poly_neg_val_Z ((rpv_num (av)))) ) ” 
  &&  “ (rat_poly_neg_guard_Z av ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((out_pre)  # "rat_poly" ->ₛ "den") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((out_pre)  # "rat_poly" ->ₛ "num") (poly_neg_val_Z ((rpv_num (av)))) )
.

(*----- Function rat_poly_is_zero -----*)

Definition rat_poly_is_zero_return_wit_1 := 
(
forall (a_pre: Z) (av: rat_poly_val) (retval: Z) (PreH1 : (poly_is_zero_result_spec_R (rpv_num (av)) retval )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
|--
  “ (rat_poly_is_zero_spec_R av retval ) ”
  &&  (rat_poly_store_Z a_pre av )
) \/
(
forall (a_pre: Z) (av: rat_poly_val) (retval: Z) (PreH1 : (poly_is_zero_result_spec_R (rpv_num (av)) retval )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
|--
  “ (rat_poly_is_zero_spec_R av retval ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
).

Definition rat_poly_is_zero_return_wit_1_split_goal_1 := 
forall (a_pre: Z) (av: rat_poly_val) (retval: Z) (PreH1 : (poly_is_zero_result_spec_R (rpv_num (av)) retval )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
|--
  “ (rat_poly_is_zero_spec_R av retval ) ”
.

Definition rat_poly_is_zero_return_wit_1_split_goal_spatial := 
forall (a_pre: Z) (av: rat_poly_val) (retval: Z) (PreH1 : (poly_is_zero_result_spec_R (rpv_num (av)) retval )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
|--
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
.

Definition rat_poly_is_zero_partial_solve_wit_1 := 
forall (a_pre: Z) (av: rat_poly_val) ,
  (rat_poly_store_Z a_pre av )
|--
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
.

(*----- Function rat_poly_eq -----*)

Definition rat_poly_eq_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (retval: Z) (PreH1 : (poly_eq_result_spec_R (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) retval )) (PreH2 : (rat_poly_eq_guard_Z av bv )) ,
  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  “ (rat_poly_eq_result_spec_R av bv retval ) ”
  &&  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_eq_workspace_result_Z ws_pre av bv )
) \/
(
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (retval: Z) (PreH1 : (poly_eq_result_spec_R (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) retval )) (PreH2 : (rat_poly_eq_guard_Z av bv )) ,
  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  “ (rat_poly_eq_result_spec_R av bv retval ) ”
  &&  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (rat_poly_eq_workspace_result_Z ws_pre av bv )
).

Definition rat_poly_eq_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (retval: Z) (PreH1 : (poly_eq_result_spec_R (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) retval )) (PreH2 : (rat_poly_eq_guard_Z av bv )) ,
  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  “ (rat_poly_eq_result_spec_R av bv retval ) ”
.

Definition rat_poly_eq_return_wit_1_split_goal_spatial := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (retval: Z) (PreH1 : (poly_eq_result_spec_R (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) retval )) (PreH2 : (rat_poly_eq_guard_Z av bv )) ,
  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (rat_poly_eq_workspace_result_Z ws_pre av bv )
.

Definition rat_poly_eq_partial_solve_wit_1_pure := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_eq_guard_Z av bv )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_workspace_undef_Z ws_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_den (bv)) ) ”
.

Definition rat_poly_eq_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_eq_guard_Z av bv )) ,
  (rat_poly_store_Z a_pre av )
  **  (rat_poly_store_Z b_pre bv )
  **  (rat_poly_workspace_undef_Z ws_pre )
|--
  “ (poly_mul_guard_Z (rpv_num (av)) (rpv_den (bv)) ) ” 
  &&  “ (rat_poly_eq_guard_Z av bv ) ”
  &&  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
.

Definition rat_poly_eq_partial_solve_wit_1 := rat_poly_eq_partial_solve_wit_1_pure -> rat_poly_eq_partial_solve_wit_1_aux.

Definition rat_poly_eq_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_eq_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (poly_mul_guard_Z (rpv_num (bv)) (rpv_den (av)) ) ”
.

Definition rat_poly_eq_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_eq_guard_Z av bv )) ,
  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
|--
  “ (poly_mul_guard_Z (rpv_num (bv)) (rpv_den (av)) ) ” 
  &&  “ (rat_poly_eq_guard_Z av bv ) ”
  &&  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
.

Definition rat_poly_eq_partial_solve_wit_2 := rat_poly_eq_partial_solve_wit_2_pure -> rat_poly_eq_partial_solve_wit_2_aux.

Definition rat_poly_eq_partial_solve_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (bv: rat_poly_val) (av: rat_poly_val) (PreH1 : (rat_poly_eq_guard_Z av bv )) ,
  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
|--
  “ (rat_poly_eq_guard_Z av bv ) ”
  &&  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp1") (poly_mul_val_Z ((rpv_num (av))) ((rpv_den (bv)))) )
  **  (poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp2") (poly_mul_val_Z ((rpv_num (bv))) ((rpv_den (av)))) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "num") (rpv_num (bv)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "den") (rpv_den (av)) )
  **  (poly_store_Z &((a_pre)  # "rat_poly" ->ₛ "num") (rpv_num (av)) )
  **  (poly_store_Z &((b_pre)  # "rat_poly" ->ₛ "den") (rpv_den (bv)) )
  **  (poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "tmp3") )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include rat_poly_Strategy_Correct.

Axiom proof_of_rat_poly_copy_return_wit_1 : rat_poly_copy_return_wit_1.
Axiom proof_of_rat_poly_copy_partial_solve_wit_1 : rat_poly_copy_partial_solve_wit_1.
Axiom proof_of_rat_poly_copy_partial_solve_wit_2 : rat_poly_copy_partial_solve_wit_2.
Axiom proof_of_rat_poly_from_arrays_return_wit_1 : rat_poly_from_arrays_return_wit_1.
Axiom proof_of_rat_poly_from_arrays_partial_solve_wit_1_pure : rat_poly_from_arrays_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_from_arrays_partial_solve_wit_1 : rat_poly_from_arrays_partial_solve_wit_1.
Axiom proof_of_rat_poly_from_arrays_partial_solve_wit_2_pure : rat_poly_from_arrays_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_from_arrays_partial_solve_wit_2 : rat_poly_from_arrays_partial_solve_wit_2.
Axiom proof_of_rat_poly_add_return_wit_1 : rat_poly_add_return_wit_1.
Axiom proof_of_rat_poly_add_partial_solve_wit_1_pure : rat_poly_add_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_add_partial_solve_wit_1 : rat_poly_add_partial_solve_wit_1.
Axiom proof_of_rat_poly_add_partial_solve_wit_2_pure : rat_poly_add_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_add_partial_solve_wit_2 : rat_poly_add_partial_solve_wit_2.
Axiom proof_of_rat_poly_add_partial_solve_wit_3_pure : rat_poly_add_partial_solve_wit_3_pure.
Axiom proof_of_rat_poly_add_partial_solve_wit_3 : rat_poly_add_partial_solve_wit_3.
Axiom proof_of_rat_poly_add_partial_solve_wit_4_pure : rat_poly_add_partial_solve_wit_4_pure.
Axiom proof_of_rat_poly_add_partial_solve_wit_4 : rat_poly_add_partial_solve_wit_4.
Axiom proof_of_rat_poly_sub_return_wit_1 : rat_poly_sub_return_wit_1.
Axiom proof_of_rat_poly_sub_partial_solve_wit_1_pure : rat_poly_sub_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_sub_partial_solve_wit_1 : rat_poly_sub_partial_solve_wit_1.
Axiom proof_of_rat_poly_sub_partial_solve_wit_2_pure : rat_poly_sub_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_sub_partial_solve_wit_2 : rat_poly_sub_partial_solve_wit_2.
Axiom proof_of_rat_poly_sub_partial_solve_wit_3_pure : rat_poly_sub_partial_solve_wit_3_pure.
Axiom proof_of_rat_poly_sub_partial_solve_wit_3 : rat_poly_sub_partial_solve_wit_3.
Axiom proof_of_rat_poly_sub_partial_solve_wit_4_pure : rat_poly_sub_partial_solve_wit_4_pure.
Axiom proof_of_rat_poly_sub_partial_solve_wit_4 : rat_poly_sub_partial_solve_wit_4.
Axiom proof_of_rat_poly_mul_return_wit_1 : rat_poly_mul_return_wit_1.
Axiom proof_of_rat_poly_mul_partial_solve_wit_1_pure : rat_poly_mul_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_mul_partial_solve_wit_1 : rat_poly_mul_partial_solve_wit_1.
Axiom proof_of_rat_poly_mul_partial_solve_wit_2_pure : rat_poly_mul_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_mul_partial_solve_wit_2 : rat_poly_mul_partial_solve_wit_2.
Axiom proof_of_rat_poly_div_return_wit_1 : rat_poly_div_return_wit_1.
Axiom proof_of_rat_poly_div_partial_solve_wit_1_pure : rat_poly_div_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_div_partial_solve_wit_1 : rat_poly_div_partial_solve_wit_1.
Axiom proof_of_rat_poly_div_partial_solve_wit_2_pure : rat_poly_div_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_div_partial_solve_wit_2 : rat_poly_div_partial_solve_wit_2.
Axiom proof_of_rat_poly_square_return_wit_1 : rat_poly_square_return_wit_1.
Axiom proof_of_rat_poly_square_partial_solve_wit_1_pure : rat_poly_square_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_square_partial_solve_wit_1 : rat_poly_square_partial_solve_wit_1.
Axiom proof_of_rat_poly_square_partial_solve_wit_2_pure : rat_poly_square_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_square_partial_solve_wit_2 : rat_poly_square_partial_solve_wit_2.
Axiom proof_of_rat_poly_neg_return_wit_1 : rat_poly_neg_return_wit_1.
Axiom proof_of_rat_poly_neg_partial_solve_wit_1_pure : rat_poly_neg_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_neg_partial_solve_wit_1 : rat_poly_neg_partial_solve_wit_1.
Axiom proof_of_rat_poly_neg_partial_solve_wit_2 : rat_poly_neg_partial_solve_wit_2.
Axiom proof_of_rat_poly_is_zero_return_wit_1 : rat_poly_is_zero_return_wit_1.
Axiom proof_of_rat_poly_is_zero_partial_solve_wit_1 : rat_poly_is_zero_partial_solve_wit_1.
Axiom proof_of_rat_poly_eq_return_wit_1 : rat_poly_eq_return_wit_1.
Axiom proof_of_rat_poly_eq_partial_solve_wit_1_pure : rat_poly_eq_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_eq_partial_solve_wit_1 : rat_poly_eq_partial_solve_wit_1.
Axiom proof_of_rat_poly_eq_partial_solve_wit_2_pure : rat_poly_eq_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_eq_partial_solve_wit_2 : rat_poly_eq_partial_solve_wit_2.
Axiom proof_of_rat_poly_eq_partial_solve_wit_3 : rat_poly_eq_partial_solve_wit_3.

End VC_Correct.
