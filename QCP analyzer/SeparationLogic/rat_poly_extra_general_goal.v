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
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_extra_lib.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function rat_poly_general_max_int -----*)

Definition rat_poly_general_max_int_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre < b_pre)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (INT_MIN <= b_pre)) (PreH5 : (b_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (b_pre = (rat_poly_max_Z (a_pre) (b_pre))) ” 
  &&  “ (INT_MIN <= b_pre) ” 
  &&  “ (b_pre <= INT_MAX) ”
  &&  emp
) \/
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre < b_pre)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (INT_MIN <= b_pre)) (PreH5 : (b_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (b_pre = (rat_poly_max_Z (a_pre) (b_pre))) ”
  &&  emp
).

Definition rat_poly_general_max_int_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre < b_pre)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (INT_MIN <= b_pre)) (PreH5 : (b_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (b_pre = (rat_poly_max_Z (a_pre) (b_pre))) ”
.

Definition rat_poly_general_max_int_return_wit_2 := 
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre >= b_pre)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (INT_MIN <= b_pre)) (PreH5 : (b_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (a_pre = (rat_poly_max_Z (a_pre) (b_pre))) ” 
  &&  “ (INT_MIN <= a_pre) ” 
  &&  “ (a_pre <= INT_MAX) ”
  &&  emp
) \/
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre >= b_pre)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (INT_MIN <= b_pre)) (PreH5 : (b_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (a_pre = (rat_poly_max_Z (a_pre) (b_pre))) ”
  &&  emp
).

Definition rat_poly_general_max_int_return_wit_2_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre >= b_pre)) (PreH2 : (INT_MIN <= a_pre)) (PreH3 : (a_pre <= INT_MAX)) (PreH4 : (INT_MIN <= b_pre)) (PreH5 : (b_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (a_pre = (rat_poly_max_Z (a_pre) (b_pre))) ”
.

(*----- Function rat_poly_pad_pair -----*)

Definition rat_poly_pad_pair_entail_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
) \/
(
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
).

Definition rat_poly_pad_pair_entail_wit_1_split_goal_spatial := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
.

Definition rat_poly_pad_pair_entail_wit_2 := 
(
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH2 : (INT_MIN <= retval_2)) (PreH3 : (retval_2 <= INT_MAX)) (PreH4 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH5 : (INT_MIN <= retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (ws_pre <> 0)) (PreH8 : (a_pre <> 0)) (PreH9 : (b_pre <> 0)) (PreH10 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH11 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH12 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (retval = (rat_poly_general_num_deg_Z (an) (bn))) ” 
  &&  “ (retval_2 = (rat_poly_general_den_deg_Z (am) (bm))) ” 
  &&  “ (rat_poly_pad_call_ready_Z la_num la_den an am retval retval_2 ) ” 
  &&  “ (rat_poly_pad_call_ready_Z lb_num lb_den bn bm retval retval_2 ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg retval retval_2 )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg retval retval_2 )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
) \/
(
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (rat_poly_pad_call_ready_Z lb_num lb_den bn bm retval retval_2 ) ” 
  &&  “ (rat_poly_pad_call_ready_Z la_num la_den an am retval retval_2 ) ” 
  &&  “ (retval_2 = (rat_poly_general_den_deg_Z (am) (bm))) ” 
  &&  “ (retval = (rat_poly_general_num_deg_Z (an) (bn))) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg retval retval_2 )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg retval retval_2 )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
).

Definition rat_poly_pad_pair_entail_wit_2_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (rat_poly_pad_call_ready_Z lb_num lb_den bn bm retval retval_2 ) ”
.

Definition rat_poly_pad_pair_entail_wit_2_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (rat_poly_pad_call_ready_Z la_num la_den an am retval retval_2 ) ”
.

Definition rat_poly_pad_pair_entail_wit_2_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (retval_2 = (rat_poly_general_den_deg_Z (am) (bm))) ”
.

Definition rat_poly_pad_pair_entail_wit_2_split_goal_4 := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (retval = (rat_poly_general_num_deg_Z (an) (bn))) ”
.

Definition rat_poly_pad_pair_entail_wit_2_split_goal_spatial := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg retval retval_2 )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg retval retval_2 )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_pad_pair_entail_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (target_num_deg: Z) (target_den_deg: Z) (PreH1 : (rat_poly_pad_spec_R la_num la_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn)))) (PreH8 : (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm)))) (PreH9 : (rat_poly_pad_call_ready_Z la_num la_den an am target_num_deg target_den_deg )) (PreH10 : (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn))) ” 
  &&  “ (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm))) ” 
  &&  “ (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_pad_pair_entail_wit_4 := 
(
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (target_num_deg: Z) (target_den_deg: Z) (PreH1 : (rat_poly_pad_spec_R lb_num lb_den target_num_deg target_den_deg (poly_pad_Z (lb_num) (target_num_deg)) (poly_pad_Z (lb_den) (target_den_deg)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn)))) (PreH8 : (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm)))) (PreH9 : (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den target_num_deg target_den_deg (poly_pad_Z (lb_num) (target_num_deg)) (poly_pad_Z (lb_den) (target_den_deg)) )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  “ (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
) \/
(
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (target_num_deg: Z) (target_den_deg: Z) (PreH1 : (rat_poly_pad_spec_R lb_num lb_den target_num_deg target_den_deg (poly_pad_Z (lb_num) (target_num_deg)) (poly_pad_Z (lb_den) (target_den_deg)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn)))) (PreH8 : (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm)))) (PreH9 : (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den target_num_deg target_den_deg (poly_pad_Z (lb_num) (target_num_deg)) (poly_pad_Z (lb_den) (target_den_deg)) )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  “ (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
).

Definition rat_poly_pad_pair_entail_wit_4_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (target_num_deg: Z) (target_den_deg: Z) (PreH1 : (rat_poly_pad_spec_R lb_num lb_den target_num_deg target_den_deg (poly_pad_Z (lb_num) (target_num_deg)) (poly_pad_Z (lb_den) (target_den_deg)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn)))) (PreH8 : (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm)))) (PreH9 : (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den target_num_deg target_den_deg (poly_pad_Z (lb_num) (target_num_deg)) (poly_pad_Z (lb_den) (target_den_deg)) )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  “ (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) ) ”
.

Definition rat_poly_pad_pair_entail_wit_4_split_goal_spatial := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (target_num_deg: Z) (target_den_deg: Z) (PreH1 : (rat_poly_pad_spec_R lb_num lb_den target_num_deg target_den_deg (poly_pad_Z (lb_num) (target_num_deg)) (poly_pad_Z (lb_den) (target_den_deg)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn)))) (PreH8 : (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm)))) (PreH9 : (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den target_num_deg target_den_deg (poly_pad_Z (lb_num) (target_num_deg)) (poly_pad_Z (lb_den) (target_den_deg)) )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_pad_pair_return_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_pad_pair_partial_solve_wit_1_pure := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "target_num_deg" ) )) # Int  |->_)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (bn <= INT_MAX) ” 
  &&  “ (INT_MIN <= bn) ” 
  &&  “ (an <= INT_MAX) ” 
  &&  “ (INT_MIN <= an) ”
.

Definition rat_poly_pad_pair_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (bn <= INT_MAX) ” 
  &&  “ (INT_MIN <= bn) ” 
  &&  “ (an <= INT_MAX) ” 
  &&  “ (INT_MIN <= an) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
.

Definition rat_poly_pad_pair_partial_solve_wit_1 := rat_poly_pad_pair_partial_solve_wit_1_pure -> rat_poly_pad_pair_partial_solve_wit_1_aux.

Definition rat_poly_pad_pair_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (PreH1 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (ws_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "target_den_deg" ) )) # Int  |->_)
  **  ((( &( "target_num_deg" ) )) # Int  |-> retval)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (bm <= INT_MAX) ” 
  &&  “ (INT_MIN <= bm) ” 
  &&  “ (am <= INT_MAX) ” 
  &&  “ (INT_MIN <= am) ”
.

Definition rat_poly_pad_pair_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (PreH1 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (ws_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
|--
  “ (bm <= INT_MAX) ” 
  &&  “ (INT_MIN <= bm) ” 
  &&  “ (am <= INT_MAX) ” 
  &&  “ (INT_MIN <= am) ” 
  &&  “ (retval = (rat_poly_max_Z (an) (bn))) ” 
  &&  “ (INT_MIN <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> bn)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> bm)
  **  (IntArray.full b_num bn lb_num )
  **  (IntArray.full b_den bm lb_den )
.

Definition rat_poly_pad_pair_partial_solve_wit_2 := rat_poly_pad_pair_partial_solve_wit_2_pure -> rat_poly_pad_pair_partial_solve_wit_2_aux.

Definition rat_poly_pad_pair_partial_solve_wit_3_pure := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (target_num_deg: Z) (target_den_deg: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn)))) (PreH7 : (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm)))) (PreH8 : (rat_poly_pad_call_ready_Z la_num la_den an am target_num_deg target_den_deg )) (PreH9 : (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "target_num_deg" ) )) # Int  |-> target_num_deg)
  **  ((( &( "target_den_deg" ) )) # Int  |-> target_den_deg)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (rat_poly_pad_call_ready_Z la_num la_den an am target_num_deg target_den_deg ) ”
.

Definition rat_poly_pad_pair_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (target_num_deg: Z) (target_den_deg: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn)))) (PreH7 : (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm)))) (PreH8 : (rat_poly_pad_call_ready_Z la_num la_den an am target_num_deg target_den_deg )) (PreH9 : (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (rat_poly_pad_call_ready_Z la_num la_den an am target_num_deg target_den_deg ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn))) ” 
  &&  “ (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm))) ” 
  &&  “ (rat_poly_pad_call_ready_Z la_num la_den an am target_num_deg target_den_deg ) ” 
  &&  “ (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_pad_pair_partial_solve_wit_3 := rat_poly_pad_pair_partial_solve_wit_3_pure -> rat_poly_pad_pair_partial_solve_wit_3_aux.

Definition rat_poly_pad_pair_partial_solve_wit_4_pure := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (target_num_deg: Z) (target_den_deg: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn)))) (PreH7 : (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm)))) (PreH8 : (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "target_num_deg" ) )) # Int  |-> target_num_deg)
  **  ((( &( "target_den_deg" ) )) # Int  |-> target_den_deg)
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg ) ”
.

Definition rat_poly_pad_pair_partial_solve_wit_4_aux := 
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (target_num_deg: Z) (target_den_deg: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn)))) (PreH7 : (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm)))) (PreH8 : (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (target_num_deg = (rat_poly_general_num_deg_Z (an) (bn))) ” 
  &&  “ (target_den_deg = (rat_poly_general_den_deg_Z (am) (bm))) ” 
  &&  “ (rat_poly_pad_call_ready_Z lb_num lb_den bn bm target_num_deg target_den_deg ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg target_num_deg target_den_deg )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den target_num_deg target_den_deg (poly_pad_Z (la_num) (target_num_deg)) (poly_pad_Z (la_den) (target_den_deg)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
.

Definition rat_poly_pad_pair_partial_solve_wit_4 := rat_poly_pad_pair_partial_solve_wit_4_pure -> rat_poly_pad_pair_partial_solve_wit_4_aux.

(*----- Function rat_poly_add_general -----*)

Definition rat_poly_add_general_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_add_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_add_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_add_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_add_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_add_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (IntArray.full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_mul_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (IntArray.full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_mul_Z ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm)))) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
|--
  “ (rat_poly_add_general_spec_R la_num la_den lb_num lb_den (rat_poly_add_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_add_general_den_Z (la_den) (lb_den) (am) (bm)) an am bn bm ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (rat_poly_add_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_add_general_den_Z (la_den) (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_mul_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (IntArray.full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_mul_Z ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm)))) )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_add_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_add_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_add_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_add_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_add_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_add_general_spec_R la_num la_den lb_num lb_den (rat_poly_add_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_add_general_den_Z (la_den) (lb_den) (am) (bm)) an am bn bm ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (rat_poly_add_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_add_general_den_Z (la_den) (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
).

Definition rat_poly_add_general_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_add_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_add_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_add_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_add_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_add_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_add_general_spec_R la_num la_den lb_num lb_den (rat_poly_add_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_add_general_den_Z (la_den) (lb_den) (am) (bm)) an am bn bm ) ”
.

Definition rat_poly_add_general_return_wit_1_split_goal_spatial := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_add_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_add_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_add_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_add_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_add_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (rat_poly_add_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_add_general_den_Z (la_den) (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_add_general_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
).

Definition rat_poly_add_general_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
.

Definition rat_poly_add_general_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
.

Definition rat_poly_add_general_partial_solve_wit_1 := rat_poly_add_general_partial_solve_wit_1_pure -> rat_poly_add_general_partial_solve_wit_1_aux.

Definition rat_poly_add_general_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_add_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (poly_frac_add_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
).

Definition rat_poly_add_general_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (poly_frac_add_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
.

Definition rat_poly_add_general_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_add_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ” 
  &&  “ (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_add_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
.

Definition rat_poly_add_general_partial_solve_wit_2 := rat_poly_add_general_partial_solve_wit_2_pure -> rat_poly_add_general_partial_solve_wit_2_aux.

(*----- Function rat_poly_sub_general -----*)

Definition rat_poly_sub_general_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_sub_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_sub_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_sub_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_sub_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_sub_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (IntArray.full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_mul_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (IntArray.full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_mul_Z ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm)))) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
|--
  “ (rat_poly_sub_general_spec_R la_num la_den lb_num lb_den (rat_poly_sub_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_sub_general_den_Z (la_den) (lb_den) (am) (bm)) an am bn bm ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (rat_poly_sub_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_sub_general_den_Z (la_den) (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_mul_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (IntArray.full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_mul_Z ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm)))) )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_sub_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_sub_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_sub_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_sub_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_sub_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_sub_general_spec_R la_num la_den lb_num lb_den (rat_poly_sub_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_sub_general_den_Z (la_den) (lb_den) (am) (bm)) an am bn bm ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (rat_poly_sub_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_sub_general_den_Z (la_den) (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
).

Definition rat_poly_sub_general_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_sub_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_sub_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_sub_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_sub_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_sub_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_sub_general_spec_R la_num la_den lb_num lb_den (rat_poly_sub_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_sub_general_den_Z (la_den) (lb_den) (am) (bm)) an am bn bm ) ”
.

Definition rat_poly_sub_general_return_wit_1_split_goal_spatial := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_sub_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_sub_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_sub_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_sub_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_sub_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (rat_poly_sub_general_num_Z (la_num) (la_den) (lb_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_sub_general_den_Z (la_den) (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_sub_general_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
).

Definition rat_poly_sub_general_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
.

Definition rat_poly_sub_general_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
.

Definition rat_poly_sub_general_partial_solve_wit_1 := rat_poly_sub_general_partial_solve_wit_1_pure -> rat_poly_sub_general_partial_solve_wit_1_aux.

Definition rat_poly_sub_general_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (poly_frac_sub_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
).

Definition rat_poly_sub_general_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (poly_frac_sub_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
.

Definition rat_poly_sub_general_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (sub_tmp2: Z) (sub_tmp1: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ” 
  &&  “ (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_sub_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (IntArray.undef_full sub_tmp1 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2 (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
.

Definition rat_poly_sub_general_partial_solve_wit_2 := rat_poly_sub_general_partial_solve_wit_2_pure -> rat_poly_sub_general_partial_solve_wit_2_aux.

(*----- Function rat_poly_mul_general -----*)

Definition rat_poly_mul_general_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_mul_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_mul_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) (poly_frac_mul_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_mul_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) (poly_frac_mul_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_mul_general_spec_R la_num la_den lb_num lb_den (rat_poly_mul_general_num_Z (la_num) (lb_num) (an) (bn)) (rat_poly_mul_general_den_Z (la_den) (lb_den) (am) (bm)) an am bn bm ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (rat_poly_mul_general_num_Z (la_num) (lb_num) (an) (bn)) (rat_poly_mul_general_den_Z (la_den) (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_mul_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_mul_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) (poly_frac_mul_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_mul_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) (poly_frac_mul_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_mul_general_spec_R la_num la_den lb_num lb_den (rat_poly_mul_general_num_Z (la_num) (lb_num) (an) (bn)) (rat_poly_mul_general_den_Z (la_den) (lb_den) (am) (bm)) an am bn bm ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (rat_poly_mul_general_num_Z (la_num) (lb_num) (an) (bn)) (rat_poly_mul_general_den_Z (la_den) (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
).

Definition rat_poly_mul_general_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_mul_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_mul_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) (poly_frac_mul_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_mul_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) (poly_frac_mul_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_mul_general_spec_R la_num la_den lb_num lb_den (rat_poly_mul_general_num_Z (la_num) (lb_num) (an) (bn)) (rat_poly_mul_general_den_Z (la_den) (lb_den) (am) (bm)) an am bn bm ) ”
.

Definition rat_poly_mul_general_return_wit_1_split_goal_spatial := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_mul_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_mul_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) (poly_frac_mul_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (poly_frac_mul_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) (poly_frac_mul_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (rat_poly_mul_general_num_Z (la_num) (lb_num) (an) (bn)) (rat_poly_mul_general_den_Z (la_den) (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_mul_general_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
).

Definition rat_poly_mul_general_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
.

Definition rat_poly_mul_general_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
.

Definition rat_poly_mul_general_partial_solve_wit_1 := rat_poly_mul_general_partial_solve_wit_1_pure -> rat_poly_mul_general_partial_solve_wit_1_aux.

Definition rat_poly_mul_general_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (poly_frac_mul_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
).

Definition rat_poly_mul_general_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (poly_frac_mul_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
.

Definition rat_poly_mul_general_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ” 
  &&  “ (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_mul_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_mul_general_partial_solve_wit_2 := rat_poly_mul_general_partial_solve_wit_2_pure -> rat_poly_mul_general_partial_solve_wit_2_aux.

(*----- Function rat_poly_div_general -----*)

Definition rat_poly_div_general_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_div_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_div_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_div_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (poly_frac_div_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_div_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_div_general_spec_R la_num la_den lb_num lb_den (rat_poly_div_general_num_Z (la_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_div_general_den_Z (la_den) (lb_num) (an) (am) (bn) (bm)) an am bn bm ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (rat_poly_div_general_num_Z (la_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_div_general_den_Z (la_den) (lb_num) (an) (am) (bn) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_div_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_div_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_div_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (poly_frac_div_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_div_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_div_general_spec_R la_num la_den lb_num lb_den (rat_poly_div_general_num_Z (la_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_div_general_den_Z (la_den) (lb_num) (an) (am) (bn) (bm)) an am bn bm ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (rat_poly_div_general_num_Z (la_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_div_general_den_Z (la_den) (lb_num) (an) (am) (bn) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
).

Definition rat_poly_div_general_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_div_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_div_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_div_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (poly_frac_div_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_div_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_div_general_spec_R la_num la_den lb_num lb_den (rat_poly_div_general_num_Z (la_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_div_general_den_Z (la_den) (lb_num) (an) (am) (bn) (bm)) an am bn bm ) ”
.

Definition rat_poly_div_general_return_wit_1_split_goal_spatial := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_div_spec_R (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (poly_frac_div_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_div_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) )) (PreH2 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH3 : (ws_pre <> 0)) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (poly_frac_div_num_Z ((rat_poly_general_pad_num_Z (la_num) (an) (bn))) ((rat_poly_general_pad_den_Z (lb_den) (am) (bm)))) (poly_frac_div_den_Z ((rat_poly_general_pad_den_Z (la_den) (am) (bm))) ((rat_poly_general_pad_num_Z (lb_num) (an) (bn)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  (rat_poly_store_Z out_pre out_num out_den (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) (rat_poly_div_general_num_Z (la_num) (lb_den) (an) (am) (bn) (bm)) (rat_poly_div_general_den_Z (la_den) (lb_num) (an) (am) (bn) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_div_general_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
).

Definition rat_poly_div_general_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
.

Definition rat_poly_div_general_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
|--
  “ (ws_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
.

Definition rat_poly_div_general_partial_solve_wit_1 := rat_poly_div_general_partial_solve_wit_1_pure -> rat_poly_div_general_partial_solve_wit_1_aux.

Definition rat_poly_div_general_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
|--
  “ (poly_frac_div_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
).

Definition rat_poly_div_general_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
|--
  “ (poly_frac_div_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ”
.

Definition rat_poly_div_general_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH8 : (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) ) ” 
  &&  “ (rat_poly_pad_pair_spec_R la_num la_den lb_num lb_den an am bn bm (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_div_general_call_ready_Z la_num la_den lb_num lb_den an am bn bm ) ”
  &&  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg (((rat_poly_general_num_deg_Z (an) (bn)) + (rat_poly_general_den_deg_Z (am) (bm)) ) - 1 ) (((rat_poly_general_den_deg_Z (am) (bm)) + (rat_poly_general_num_deg_Z (an) (bn)) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (la_num) (an) (bn)) (rat_poly_general_pad_den_Z (la_den) (am) (bm)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den (rat_poly_general_num_deg_Z (an) (bn)) (rat_poly_general_den_deg_Z (am) (bm)) (rat_poly_general_pad_num_Z (lb_num) (an) (bn)) (rat_poly_general_pad_den_Z (lb_den) (am) (bm)) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
  **  (rat_poly_store_Z b_pre b_num b_den bn bm lb_num lb_den )
.

Definition rat_poly_div_general_partial_solve_wit_2 := rat_poly_div_general_partial_solve_wit_2_pure -> rat_poly_div_general_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_rat_poly_general_max_int_return_wit_1 : rat_poly_general_max_int_return_wit_1.
Axiom proof_of_rat_poly_general_max_int_return_wit_2 : rat_poly_general_max_int_return_wit_2.
Axiom proof_of_rat_poly_pad_pair_entail_wit_1 : rat_poly_pad_pair_entail_wit_1.
Axiom proof_of_rat_poly_pad_pair_entail_wit_2 : rat_poly_pad_pair_entail_wit_2.
Axiom proof_of_rat_poly_pad_pair_entail_wit_3 : rat_poly_pad_pair_entail_wit_3.
Axiom proof_of_rat_poly_pad_pair_entail_wit_4 : rat_poly_pad_pair_entail_wit_4.
Axiom proof_of_rat_poly_pad_pair_return_wit_1 : rat_poly_pad_pair_return_wit_1.
Axiom proof_of_rat_poly_pad_pair_partial_solve_wit_1_pure : rat_poly_pad_pair_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_pad_pair_partial_solve_wit_1 : rat_poly_pad_pair_partial_solve_wit_1.
Axiom proof_of_rat_poly_pad_pair_partial_solve_wit_2_pure : rat_poly_pad_pair_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_pad_pair_partial_solve_wit_2 : rat_poly_pad_pair_partial_solve_wit_2.
Axiom proof_of_rat_poly_pad_pair_partial_solve_wit_3_pure : rat_poly_pad_pair_partial_solve_wit_3_pure.
Axiom proof_of_rat_poly_pad_pair_partial_solve_wit_3 : rat_poly_pad_pair_partial_solve_wit_3.
Axiom proof_of_rat_poly_pad_pair_partial_solve_wit_4_pure : rat_poly_pad_pair_partial_solve_wit_4_pure.
Axiom proof_of_rat_poly_pad_pair_partial_solve_wit_4 : rat_poly_pad_pair_partial_solve_wit_4.
Axiom proof_of_rat_poly_add_general_return_wit_1 : rat_poly_add_general_return_wit_1.
Axiom proof_of_rat_poly_add_general_partial_solve_wit_1_pure : rat_poly_add_general_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_add_general_partial_solve_wit_1 : rat_poly_add_general_partial_solve_wit_1.
Axiom proof_of_rat_poly_add_general_partial_solve_wit_2_pure : rat_poly_add_general_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_add_general_partial_solve_wit_2 : rat_poly_add_general_partial_solve_wit_2.
Axiom proof_of_rat_poly_sub_general_return_wit_1 : rat_poly_sub_general_return_wit_1.
Axiom proof_of_rat_poly_sub_general_partial_solve_wit_1_pure : rat_poly_sub_general_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_sub_general_partial_solve_wit_1 : rat_poly_sub_general_partial_solve_wit_1.
Axiom proof_of_rat_poly_sub_general_partial_solve_wit_2_pure : rat_poly_sub_general_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_sub_general_partial_solve_wit_2 : rat_poly_sub_general_partial_solve_wit_2.
Axiom proof_of_rat_poly_mul_general_return_wit_1 : rat_poly_mul_general_return_wit_1.
Axiom proof_of_rat_poly_mul_general_partial_solve_wit_1_pure : rat_poly_mul_general_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_mul_general_partial_solve_wit_1 : rat_poly_mul_general_partial_solve_wit_1.
Axiom proof_of_rat_poly_mul_general_partial_solve_wit_2_pure : rat_poly_mul_general_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_mul_general_partial_solve_wit_2 : rat_poly_mul_general_partial_solve_wit_2.
Axiom proof_of_rat_poly_div_general_return_wit_1 : rat_poly_div_general_return_wit_1.
Axiom proof_of_rat_poly_div_general_partial_solve_wit_1_pure : rat_poly_div_general_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_div_general_partial_solve_wit_1 : rat_poly_div_general_partial_solve_wit_1.
Axiom proof_of_rat_poly_div_general_partial_solve_wit_2_pure : rat_poly_div_general_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_div_general_partial_solve_wit_2 : rat_poly_div_general_partial_solve_wit_2.

End VC_Correct.
