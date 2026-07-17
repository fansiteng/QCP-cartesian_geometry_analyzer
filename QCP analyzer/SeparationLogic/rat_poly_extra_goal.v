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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH2 : (INT_MIN <= retval_2)) (PreH3 : (retval_2 <= INT_MAX)) (PreH4 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH5 : (INT_MIN <= retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (ws_pre <> 0)) (PreH8 : (a_pre <> 0)) (PreH9 : (b_pre <> 0)) (PreH10 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH11 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH12 : (ws_pre <> 0)) (PreH13 : (a_pre <> 0)) (PreH14 : (b_pre <> 0)) (PreH15 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH16 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH17 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (ws_pre <> 0)) (PreH21 : (a_pre <> 0)) (PreH22 : (b_pre <> 0)) (PreH23 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH24 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH25 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (ws_pre <> 0)) (PreH21 : (a_pre <> 0)) (PreH22 : (b_pre <> 0)) (PreH23 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH24 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH25 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (ws_pre <> 0)) (PreH21 : (a_pre <> 0)) (PreH22 : (b_pre <> 0)) (PreH23 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH24 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH25 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (ws_pre <> 0)) (PreH21 : (a_pre <> 0)) (PreH22 : (b_pre <> 0)) (PreH23 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH24 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH25 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (ws_pre <> 0)) (PreH21 : (a_pre <> 0)) (PreH22 : (b_pre <> 0)) (PreH23 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH24 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH25 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (retval_2: Z) (PreH1 : (bm <= INT_MAX)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bm >= INT_MIN)) (PreH6 : (bn >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (retval_2 = (rat_poly_max_Z (am) (bm)))) (PreH10 : (INT_MIN <= retval_2)) (PreH11 : (retval_2 <= INT_MAX)) (PreH12 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH13 : (INT_MIN <= retval)) (PreH14 : (retval <= INT_MAX)) (PreH15 : (ws_pre <> 0)) (PreH16 : (a_pre <> 0)) (PreH17 : (b_pre <> 0)) (PreH18 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH19 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH20 : (ws_pre <> 0)) (PreH21 : (a_pre <> 0)) (PreH22 : (b_pre <> 0)) (PreH23 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH24 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH25 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (ws_pre <> 0)) (PreH7 : (a_pre <> 0)) (PreH8 : (b_pre <> 0)) (PreH9 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH10 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH11 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (ws_pre <> 0)) (PreH7 : (a_pre <> 0)) (PreH8 : (b_pre <> 0)) (PreH9 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH10 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH11 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (PreH1 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (ws_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (ws_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH13 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH14 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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
forall (b_pre: Z) (a_pre: Z) (ws_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (bm: Z) (bn: Z) (am: Z) (an: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (retval: Z) (PreH1 : (retval = (rat_poly_max_Z (an) (bn)))) (PreH2 : (INT_MIN <= retval)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (ws_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH8 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH9 : (ws_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH13 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH14 : (rat_poly_pad_pair_call_ready_Z la_num la_den lb_num lb_den an am bn bm )) ,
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

(*----- Function rat_poly_square_general -----*)

Definition rat_poly_square_general_entail_wit_1 := 
(
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH7 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH8 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH9 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH10 : (out_pre <> a_pre)) (PreH11 : (0 <= an)) (PreH12 : (0 <= am)) (PreH13 : (an < INT_MAX)) (PreH14 : (am < INT_MAX)) (PreH15 : ((Zlength (la_num)) = an)) (PreH16 : ((Zlength (la_den)) = am)) (PreH17 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full rhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full rhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
|--
  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am ) ” 
  &&  “ (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg ((an + an ) - 1 ) ((am + am ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
) \/
(
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (ws_pre <> 0)) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH13 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH14 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH15 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH16 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH17 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH18 : (out_pre <> a_pre)) (PreH19 : (0 <= an)) (PreH20 : (0 <= am)) (PreH21 : (an < INT_MAX)) (PreH22 : (am < INT_MAX)) (PreH23 : ((Zlength (la_num)) = an)) (PreH24 : ((Zlength (la_den)) = am)) (PreH25 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full rhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full rhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
|--
  “ (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg ((an + an ) - 1 ) ((am + am ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
).

Definition rat_poly_square_general_entail_wit_1_split_goal_1 := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (ws_pre <> 0)) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH13 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH14 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH15 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH16 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH17 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH18 : (out_pre <> a_pre)) (PreH19 : (0 <= an)) (PreH20 : (0 <= am)) (PreH21 : (an < INT_MAX)) (PreH22 : (am < INT_MAX)) (PreH23 : ((Zlength (la_num)) = an)) (PreH24 : ((Zlength (la_den)) = am)) (PreH25 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full rhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full rhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
|--
  “ (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am ) ”
.

Definition rat_poly_square_general_entail_wit_1_split_goal_spatial := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (am <= INT_MAX)) (PreH4 : (an <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (am >= INT_MIN)) (PreH8 : (an >= INT_MIN)) (PreH9 : (ws_pre <> 0)) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH13 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH14 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH15 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH16 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH17 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH18 : (out_pre <> a_pre)) (PreH19 : (0 <= an)) (PreH20 : (0 <= am)) (PreH21 : (an < INT_MAX)) (PreH22 : (am < INT_MAX)) (PreH23 : ((Zlength (la_num)) = an)) (PreH24 : ((Zlength (la_den)) = am)) (PreH25 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full rhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full rhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
|--
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg ((an + an ) - 1 ) ((am + am ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
.

Definition rat_poly_square_general_return_wit_1 := 
(
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_mul_spec_R la_num la_den la_num la_den (poly_frac_mul_num_Z (la_num) (la_num)) (poly_frac_mul_den_Z (la_den) (la_den)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) (PreH8 : (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am )) ,
  (rat_poly_store_Z out_pre out_num out_den ((an + an ) - 1 ) ((am + am ) - 1 ) (poly_frac_mul_num_Z (la_num) (la_num)) (poly_frac_mul_den_Z (la_den) (la_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  “ (rat_poly_mul_general_spec_R la_num la_den la_num la_den (rat_poly_mul_general_num_Z (la_num) (la_num) (an) (an)) (rat_poly_mul_general_den_Z (la_den) (la_den) (am) (am)) an am an am ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den ((an + an ) - 1 ) ((am + am ) - 1 ) (rat_poly_mul_general_num_Z (la_num) (la_num) (an) (an)) (rat_poly_mul_general_den_Z (la_den) (la_den) (am) (am)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
) \/
(
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_mul_spec_R la_num la_den la_num la_den (poly_frac_mul_num_Z (la_num) (la_num)) (poly_frac_mul_den_Z (la_den) (la_den)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) (PreH8 : (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am )) ,
  (rat_poly_store_Z out_pre out_num out_den ((an + an ) - 1 ) ((am + am ) - 1 ) (poly_frac_mul_num_Z (la_num) (la_num)) (poly_frac_mul_den_Z (la_den) (la_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  “ (rat_poly_mul_general_spec_R la_num la_den la_num la_den (rat_poly_mul_general_num_Z (la_num) (la_num) (an) (an)) (rat_poly_mul_general_den_Z (la_den) (la_den) (am) (am)) an am an am ) ”
  &&  (rat_poly_store_Z out_pre out_num out_den ((an + an ) - 1 ) ((am + am ) - 1 ) (rat_poly_mul_general_num_Z (la_num) (la_num) (an) (an)) (rat_poly_mul_general_den_Z (la_den) (la_den) (am) (am)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
).

Definition rat_poly_square_general_return_wit_1_split_goal_1 := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_mul_spec_R la_num la_den la_num la_den (poly_frac_mul_num_Z (la_num) (la_num)) (poly_frac_mul_den_Z (la_den) (la_den)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) (PreH8 : (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am )) ,
  (rat_poly_store_Z out_pre out_num out_den ((an + an ) - 1 ) ((am + am ) - 1 ) (poly_frac_mul_num_Z (la_num) (la_num)) (poly_frac_mul_den_Z (la_den) (la_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  “ (rat_poly_mul_general_spec_R la_num la_den la_num la_den (rat_poly_mul_general_num_Z (la_num) (la_num) (an) (an)) (rat_poly_mul_general_den_Z (la_den) (la_den) (am) (am)) an am an am ) ”
.

Definition rat_poly_square_general_return_wit_1_split_goal_spatial := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (poly_frac_mul_spec_R la_num la_den la_num la_den (poly_frac_mul_num_Z (la_num) (la_num)) (poly_frac_mul_den_Z (la_den) (la_den)) )) (PreH2 : (ws_pre <> 0)) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH6 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH7 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) (PreH8 : (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am )) ,
  (rat_poly_store_Z out_pre out_num out_den ((an + an ) - 1 ) ((am + am ) - 1 ) (poly_frac_mul_num_Z (la_num) (la_num)) (poly_frac_mul_den_Z (la_den) (la_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  (rat_poly_store_Z out_pre out_num out_den ((an + an ) - 1 ) ((am + am ) - 1 ) (rat_poly_mul_general_num_Z (la_num) (la_num) (an) (an)) (rat_poly_mul_general_den_Z (la_den) (la_den) (am) (am)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
.

Definition rat_poly_square_general_partial_solve_wit_1_pure := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH7 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH8 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH9 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH10 : (out_pre <> a_pre)) (PreH11 : (0 <= an)) (PreH12 : (0 <= am)) (PreH13 : (an < INT_MAX)) (PreH14 : (am < INT_MAX)) (PreH15 : ((Zlength (la_num)) = an)) (PreH16 : ((Zlength (la_den)) = am)) (PreH17 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  ((( &( "m" ) )) # Int  |-> am)
  **  ((( &( "n" ) )) # Int  |-> an)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> old_lhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> old_lhs_den_deg)
  **  (IntArray.undef_full lhs_num an )
  **  (IntArray.undef_full lhs_den am )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_num an )
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
|--
  “ (0 <= an) ” 
  &&  “ (an <= an) ” 
  &&  “ (an < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = an) ”
.

Definition rat_poly_square_general_partial_solve_wit_1_aux := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH7 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH8 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH9 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH10 : (out_pre <> a_pre)) (PreH11 : (0 <= an)) (PreH12 : (0 <= am)) (PreH13 : (an < INT_MAX)) (PreH14 : (am < INT_MAX)) (PreH15 : ((Zlength (la_num)) = an)) (PreH16 : ((Zlength (la_den)) = am)) (PreH17 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> old_lhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> old_lhs_den_deg)
  **  (IntArray.undef_full lhs_num an )
  **  (IntArray.undef_full lhs_den am )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_num an )
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full a_den am la_den )
|--
  “ (0 <= an) ” 
  &&  “ (an <= an) ” 
  &&  “ (an < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = an) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs")) ” 
  &&  “ (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs")) ” 
  &&  “ (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs")) ” 
  &&  “ (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs")) ” 
  &&  “ (out_pre <> a_pre) ” 
  &&  “ (0 <= an) ” 
  &&  “ (0 <= am) ” 
  &&  “ (an < INT_MAX) ” 
  &&  “ (am < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = an) ” 
  &&  “ ((Zlength (la_den)) = am) ” 
  &&  “ (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am ) ”
  &&  (IntArray.undef_full lhs_num an )
  **  (IntArray.full a_num an la_num )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> old_lhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> old_lhs_den_deg)
  **  (IntArray.undef_full lhs_den am )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_num an )
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_den am la_den )
.

Definition rat_poly_square_general_partial_solve_wit_1 := rat_poly_square_general_partial_solve_wit_1_pure -> rat_poly_square_general_partial_solve_wit_1_aux.

Definition rat_poly_square_general_partial_solve_wit_2_pure := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH7 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH8 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH9 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH10 : (out_pre <> a_pre)) (PreH11 : (0 <= an)) (PreH12 : (0 <= am)) (PreH13 : (an < INT_MAX)) (PreH14 : (am < INT_MAX)) (PreH15 : ((Zlength (la_num)) = an)) (PreH16 : ((Zlength (la_den)) = am)) (PreH17 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  ((( &( "m" ) )) # Int  |-> am)
  **  ((( &( "n" ) )) # Int  |-> an)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> old_lhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> old_lhs_den_deg)
  **  (IntArray.undef_full lhs_den am )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_num an )
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_den am la_den )
|--
  “ (0 <= am) ” 
  &&  “ (am <= am) ” 
  &&  “ (am < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = am) ”
.

Definition rat_poly_square_general_partial_solve_wit_2_aux := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (old_lhs_den_deg: Z) (old_lhs_num_deg: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH7 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH8 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH9 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH10 : (out_pre <> a_pre)) (PreH11 : (0 <= an)) (PreH12 : (0 <= am)) (PreH13 : (an < INT_MAX)) (PreH14 : (am < INT_MAX)) (PreH15 : ((Zlength (la_num)) = an)) (PreH16 : ((Zlength (la_den)) = am)) (PreH17 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> old_lhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> old_lhs_den_deg)
  **  (IntArray.undef_full lhs_den am )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_num an )
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
  **  (IntArray.full a_den am la_den )
|--
  “ (0 <= am) ” 
  &&  “ (am <= am) ” 
  &&  “ (am < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = am) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs")) ” 
  &&  “ (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs")) ” 
  &&  “ (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs")) ” 
  &&  “ (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs")) ” 
  &&  “ (out_pre <> a_pre) ” 
  &&  “ (0 <= an) ” 
  &&  “ (0 <= am) ” 
  &&  “ (an < INT_MAX) ” 
  &&  “ (am < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = an) ” 
  &&  “ ((Zlength (la_den)) = am) ” 
  &&  “ (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am ) ”
  &&  (IntArray.undef_full lhs_den am )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> old_lhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> old_lhs_den_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_num an )
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
.

Definition rat_poly_square_general_partial_solve_wit_2 := rat_poly_square_general_partial_solve_wit_2_pure -> rat_poly_square_general_partial_solve_wit_2_aux.

Definition rat_poly_square_general_partial_solve_wit_3_pure := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH7 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH8 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH9 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH10 : (out_pre <> a_pre)) (PreH11 : (0 <= an)) (PreH12 : (0 <= am)) (PreH13 : (an < INT_MAX)) (PreH14 : (am < INT_MAX)) (PreH15 : ((Zlength (la_num)) = an)) (PreH16 : ((Zlength (la_den)) = am)) (PreH17 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  ((( &( "m" ) )) # Int  |-> am)
  **  ((( &( "n" ) )) # Int  |-> an)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_num an )
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
|--
  “ (0 <= an) ” 
  &&  “ (an <= an) ” 
  &&  “ (an < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = an) ”
.

Definition rat_poly_square_general_partial_solve_wit_3_aux := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH7 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH8 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH9 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH10 : (out_pre <> a_pre)) (PreH11 : (0 <= an)) (PreH12 : (0 <= am)) (PreH13 : (an < INT_MAX)) (PreH14 : (am < INT_MAX)) (PreH15 : ((Zlength (la_num)) = an)) (PreH16 : ((Zlength (la_den)) = am)) (PreH17 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_num an )
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
|--
  “ (0 <= an) ” 
  &&  “ (an <= an) ” 
  &&  “ (an < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = an) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs")) ” 
  &&  “ (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs")) ” 
  &&  “ (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs")) ” 
  &&  “ (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs")) ” 
  &&  “ (out_pre <> a_pre) ” 
  &&  “ (0 <= an) ” 
  &&  “ (0 <= am) ” 
  &&  “ (an < INT_MAX) ” 
  &&  “ (am < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = an) ” 
  &&  “ ((Zlength (la_den)) = am) ” 
  &&  “ (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am ) ”
  &&  (IntArray.undef_full rhs_num an )
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
.

Definition rat_poly_square_general_partial_solve_wit_3 := rat_poly_square_general_partial_solve_wit_3_pure -> rat_poly_square_general_partial_solve_wit_3_aux.

Definition rat_poly_square_general_partial_solve_wit_4_pure := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH7 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH8 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH9 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH10 : (out_pre <> a_pre)) (PreH11 : (0 <= an)) (PreH12 : (0 <= am)) (PreH13 : (an < INT_MAX)) (PreH14 : (am < INT_MAX)) (PreH15 : ((Zlength (la_num)) = an)) (PreH16 : ((Zlength (la_den)) = am)) (PreH17 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full rhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  ((( &( "m" ) )) # Int  |-> am)
  **  ((( &( "n" ) )) # Int  |-> an)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
|--
  “ (0 <= am) ” 
  &&  “ (am <= am) ” 
  &&  “ (am < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = am) ”
.

Definition rat_poly_square_general_partial_solve_wit_4_aux := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (old_rhs_den_deg: Z) (old_rhs_num_deg: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH7 : (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH8 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs"))) (PreH9 : (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs"))) (PreH10 : (out_pre <> a_pre)) (PreH11 : (0 <= an)) (PreH12 : (0 <= am)) (PreH13 : (an < INT_MAX)) (PreH14 : (am < INT_MAX)) (PreH15 : ((Zlength (la_num)) = an)) (PreH16 : ((Zlength (la_den)) = am)) (PreH17 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) ,
  (IntArray.full rhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  (IntArray.undef_full rhs_den am )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
|--
  “ (0 <= am) ” 
  &&  “ (am <= am) ” 
  &&  “ (am < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = am) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs")) ” 
  &&  “ (out_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs")) ” 
  &&  “ (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs")) ” 
  &&  “ (a_pre <> &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs")) ” 
  &&  “ (out_pre <> a_pre) ” 
  &&  “ (0 <= an) ” 
  &&  “ (0 <= am) ” 
  &&  “ (an < INT_MAX) ” 
  &&  “ (am < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = an) ” 
  &&  “ ((Zlength (la_den)) = am) ” 
  &&  “ (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am ) ”
  &&  (IntArray.undef_full rhs_den am )
  **  (IntArray.full a_den am la_den )
  **  (IntArray.full rhs_num an (poly_pad_Z (la_num) (an)) )
  **  (IntArray.full a_num an la_num )
  **  (IntArray.full lhs_den am (poly_pad_Z (la_den) (am)) )
  **  (IntArray.full lhs_num an (poly_pad_Z (la_num) (an)) )
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num")) # Ptr  |-> lhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "num_deg")) # Int  |-> an)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den")) # Ptr  |-> lhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs" .ₛ "den_deg")) # Int  |-> am)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num")) # Ptr  |-> rhs_num)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "num_deg")) # Int  |-> old_rhs_num_deg)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den")) # Ptr  |-> rhs_den)
  **  ((&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs" .ₛ "den_deg")) # Int  |-> old_rhs_den_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num ((an + an ) - 1 ) )
  **  (IntArray.undef_full out_den ((am + am ) - 1 ) )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> an)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> am)
.

Definition rat_poly_square_general_partial_solve_wit_4 := rat_poly_square_general_partial_solve_wit_4_pure -> rat_poly_square_general_partial_solve_wit_4_aux.

Definition rat_poly_square_general_partial_solve_wit_5_pure := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) (PreH7 : (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> an)
  **  ((( &( "m" ) )) # Int  |-> am)
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg ((an + an ) - 1 ) ((am + am ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am ) ”
.

Definition rat_poly_square_general_partial_solve_wit_5_aux := 
forall (a_pre: Z) (out_pre: Z) (ws_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (am: Z) (an: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (rhs_den: Z) (rhs_num: Z) (lhs_den: Z) (lhs_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0)) (PreH5 : (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0)) (PreH6 : (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am )) (PreH7 : (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg ((an + an ) - 1 ) ((am + am ) - 1 ) )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
|--
  “ (out_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am ) ” 
  &&  “ (ws_pre <> 0) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") <> 0) ” 
  &&  “ (rat_poly_mul_general_call_ready_Z la_num la_den la_num la_den an am an am ) ” 
  &&  “ (poly_frac_mul_call_ready_Z la_num la_den la_num la_den an am ) ”
  &&  (rat_poly_store_undef_Z out_pre out_num out_den old_out_num_deg old_out_den_deg ((an + an ) - 1 ) ((am + am ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "lhs") lhs_num lhs_den an am la_num la_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_poly_binary_workspace" ->ₛ "rhs") rhs_num rhs_den an am la_num la_den )
  **  (rat_poly_store_Z a_pre a_num a_den an am la_num la_den )
.

Definition rat_poly_square_general_partial_solve_wit_5 := rat_poly_square_general_partial_solve_wit_5_pure -> rat_poly_square_general_partial_solve_wit_5_aux.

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

(*----- Function poly_neg_copy -----*)

Definition poly_neg_copy_safety_wit_1 := 
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l)) = n_pre)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.undef_full out_pre n_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_neg_copy_safety_wit_2 := 
(
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
  **  (IntArray.undef_seg out_pre i n_pre )
|--
  “ ((Znth i l 0) <> (INT_MIN)) ”
) \/
(
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
  **  (IntArray.undef_seg out_pre i n_pre )
|--
  “ ((Znth i l 0) <> (INT_MIN)) ”
).

Definition poly_neg_copy_safety_wit_2_split_goal_1 := 
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
  **  (IntArray.undef_seg out_pre i n_pre )
|--
  “ ((Znth i l 0) <> (INT_MIN)) ”
.

Definition poly_neg_copy_safety_wit_3 := 
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app ((poly_neg_Z ((sublist (0) (i) (l))))) ((cons ((-(Znth i l 0))) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) n_pre )
  **  (IntArray.full a_pre n_pre l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition poly_neg_copy_entail_wit_1 := 
(
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l)) = n_pre)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((INT_MIN <= (-(Znth k_2 l 0))) /\ ((-(Znth k_2 l 0)) <= INT_MAX)))) ,
  (IntArray.undef_full out_pre n_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX))) ”
  &&  (IntArray.seg out_pre 0 0 (poly_neg_Z ((sublist (0) (0) (l)))) )
  **  (IntArray.undef_seg out_pre 0 n_pre )
  **  (IntArray.full a_pre n_pre l )
) \/
(
forall (n_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l)) = n_pre)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((INT_MIN <= (-(Znth k_2 l 0))) /\ ((-(Znth k_2 l 0)) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_neg_Z ((sublist (0) (0) (l)))) = (@nil Z)) ”
  &&  emp
).

Definition poly_neg_copy_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l)) = n_pre)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((INT_MIN <= (-(Znth k_2 l 0))) /\ ((-(Znth k_2 l 0)) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_neg_Z ((sublist (0) (0) (l)))) = (@nil Z)) ”
.

Definition poly_neg_copy_entail_wit_2 := 
(
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app ((poly_neg_Z ((sublist (0) (i) (l))))) ((cons ((-(Znth i l 0))) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) n_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX))) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (poly_neg_Z ((sublist (0) ((i + 1 )) (l)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) n_pre )
  **  (IntArray.full a_pre n_pre l )
) \/
(
forall (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((app ((poly_neg_Z ((sublist (0) (i) (l))))) ((cons ((-(Znth i l 0))) ((@nil Z))))) = (poly_neg_Z ((sublist (0) ((i + 1 )) (l))))) ”
  &&  emp
).

Definition poly_neg_copy_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((app ((poly_neg_Z ((sublist (0) (i) (l))))) ((cons ((-(Znth i l 0))) ((@nil Z))))) = (poly_neg_Z ((sublist (0) ((i + 1 )) (l))))) ”
.

Definition poly_neg_copy_return_wit_1 := 
(
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
  **  (IntArray.undef_seg out_pre i n_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  (IntArray.full out_pre n_pre (poly_neg_Z (l)) )
  **  (IntArray.full a_pre n_pre l )
) \/
(
forall (n_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
|--
  (IntArray.full out_pre n_pre (poly_neg_Z (l)) )
).

Definition poly_neg_copy_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
|--
  (IntArray.full out_pre n_pre (poly_neg_Z (l)) )
.

Definition poly_neg_copy_partial_solve_wit_1 := 
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
  **  (IntArray.undef_seg out_pre i n_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX))) ”
  &&  (((a_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a_pre i 0 n_pre l )
  **  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
  **  (IntArray.undef_seg out_pre i n_pre )
.

Definition poly_neg_copy_partial_solve_wit_2 := 
forall (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l )
  **  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
  **  (IntArray.undef_seg out_pre i n_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= (-(Znth k l 0))) /\ ((-(Znth k l 0)) <= INT_MAX))) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) n_pre )
  **  (IntArray.full a_pre n_pre l )
  **  (IntArray.seg out_pre 0 i (poly_neg_Z ((sublist (0) (i) (l)))) )
.

(*----- Function poly_pad_copy -----*)

Definition poly_pad_copy_safety_wit_1 := 
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= target_pre)) (PreH3 : (target_pre < INT_MAX)) (PreH4 : ((Zlength (l)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "target" ) )) # Int  |-> target_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.undef_full out_pre target_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_pad_copy_safety_wit_2 := 
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) target_pre )
  **  (IntArray.full a_pre n_pre l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "target" ) )) # Int  |-> target_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition poly_pad_copy_safety_wit_3 := 
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < target_pre)) (PreH2 : (n_pre <= i)) (PreH3 : (i <= target_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "target" ) )) # Int  |-> target_pre)
  **  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.seg out_pre n_pre i (zeros ((i - n_pre ))) )
  **  (IntArray.undef_seg out_pre i target_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_pad_copy_safety_wit_4 := 
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < target_pre)) (PreH2 : (n_pre <= i)) (PreH3 : (i <= target_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre n_pre (i + 1 ) (app ((zeros ((i - n_pre )))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) target_pre )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "target" ) )) # Int  |-> target_pre)
  **  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.full a_pre n_pre l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition poly_pad_copy_entail_wit_1 := 
(
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= target_pre)) (PreH3 : (target_pre < INT_MAX)) (PreH4 : ((Zlength (l)) = n_pre)) ,
  (IntArray.undef_full out_pre target_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= target_pre) ” 
  &&  “ (target_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ”
  &&  (IntArray.seg out_pre 0 0 (sublist (0) (0) (l)) )
  **  (IntArray.undef_seg out_pre 0 target_pre )
  **  (IntArray.full a_pre n_pre l )
) \/
(
forall (target_pre: Z) (n_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= target_pre)) (PreH3 : (target_pre < INT_MAX)) (PreH4 : ((Zlength (l)) = n_pre)) ,
  TT && emp 
|--
  “ ((sublist (0) (0) (l)) = (@nil Z)) ”
  &&  emp
).

Definition poly_pad_copy_entail_wit_1_split_goal_1 := 
forall (target_pre: Z) (n_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= target_pre)) (PreH3 : (target_pre < INT_MAX)) (PreH4 : ((Zlength (l)) = n_pre)) ,
  TT && emp 
|--
  “ ((sublist (0) (0) (l)) = (@nil Z)) ”
.

Definition poly_pad_copy_entail_wit_2 := 
(
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) target_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= target_pre) ” 
  &&  “ (target_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (IntArray.undef_seg out_pre (i + 1 ) target_pre )
  **  (IntArray.full a_pre n_pre l )
) \/
(
forall (target_pre: Z) (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (i) (l))) ((cons ((Znth i l 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) (l))) ”
  &&  emp
).

Definition poly_pad_copy_entail_wit_2_split_goal_1 := 
forall (target_pre: Z) (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (i) (l))) ((cons ((Znth i l 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) (l))) ”
.

Definition poly_pad_copy_entail_wit_3 := 
(
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg out_pre i target_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (n_pre <= n_pre) ” 
  &&  “ (n_pre <= target_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= target_pre) ” 
  &&  “ (target_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ”
  &&  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.seg out_pre n_pre n_pre (zeros ((n_pre - n_pre ))) )
  **  (IntArray.undef_seg out_pre n_pre target_pre )
  **  (IntArray.full a_pre n_pre l )
) \/
(
forall (target_pre: Z) (n_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 i (sublist (0) (i) (l)) )
|--
  “ ((zeros ((n_pre - n_pre ))) = (@nil Z)) ”
  &&  (IntArray.seg out_pre 0 n_pre l )
).

Definition poly_pad_copy_entail_wit_3_split_goal_1 := 
forall (target_pre: Z) (n_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 i (sublist (0) (i) (l)) )
|--
  “ ((zeros ((n_pre - n_pre ))) = (@nil Z)) ”
.

Definition poly_pad_copy_entail_wit_3_split_goal_spatial := 
forall (target_pre: Z) (n_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 i (sublist (0) (i) (l)) )
|--
  (IntArray.seg out_pre 0 n_pre l )
.

Definition poly_pad_copy_entail_wit_4 := 
(
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < target_pre)) (PreH2 : (n_pre <= i)) (PreH3 : (i <= target_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre n_pre (i + 1 ) (app ((zeros ((i - n_pre )))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) target_pre )
  **  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (n_pre <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= target_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= target_pre) ” 
  &&  “ (target_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ”
  &&  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.seg out_pre n_pre (i + 1 ) (zeros (((i + 1 ) - n_pre ))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) target_pre )
  **  (IntArray.full a_pre n_pre l )
) \/
(
forall (target_pre: Z) (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < target_pre)) (PreH2 : (n_pre <= i)) (PreH3 : (i <= target_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  TT && emp 
|--
  “ ((app ((zeros ((i - n_pre )))) ((cons (0) ((@nil Z))))) = (zeros (((i + 1 ) - n_pre )))) ”
  &&  emp
).

Definition poly_pad_copy_entail_wit_4_split_goal_1 := 
forall (target_pre: Z) (n_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < target_pre)) (PreH2 : (n_pre <= i)) (PreH3 : (i <= target_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  TT && emp 
|--
  “ ((app ((zeros ((i - n_pre )))) ((cons (0) ((@nil Z))))) = (zeros (((i + 1 ) - n_pre )))) ”
.

Definition poly_pad_copy_return_wit_1 := 
(
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= target_pre)) (PreH2 : (n_pre <= i)) (PreH3 : (i <= target_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.seg out_pre n_pre i (zeros ((i - n_pre ))) )
  **  (IntArray.undef_seg out_pre i target_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  (IntArray.full out_pre target_pre (poly_pad_Z (l) (target_pre)) )
  **  (IntArray.full a_pre n_pre l )
) \/
(
forall (target_pre: Z) (n_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= target_pre)) (PreH2 : (n_pre <= i)) (PreH3 : (i <= target_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.seg out_pre n_pre i (zeros ((i - n_pre ))) )
|--
  (IntArray.full out_pre target_pre (poly_pad_Z (l) (target_pre)) )
).

Definition poly_pad_copy_return_wit_1_split_goal_spatial := 
forall (target_pre: Z) (n_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= target_pre)) (PreH2 : (n_pre <= i)) (PreH3 : (i <= target_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.seg out_pre n_pre i (zeros ((i - n_pre ))) )
|--
  (IntArray.full out_pre target_pre (poly_pad_Z (l) (target_pre)) )
.

Definition poly_pad_copy_partial_solve_wit_1 := 
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg out_pre i target_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= target_pre) ” 
  &&  “ (target_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ”
  &&  (((a_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a_pre i 0 n_pre l )
  **  (IntArray.seg out_pre 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg out_pre i target_pre )
.

Definition poly_pad_copy_partial_solve_wit_2 := 
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.full a_pre n_pre l )
  **  (IntArray.seg out_pre 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg out_pre i target_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= target_pre) ” 
  &&  “ (target_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) target_pre )
  **  (IntArray.full a_pre n_pre l )
  **  (IntArray.seg out_pre 0 i (sublist (0) (i) (l)) )
.

Definition poly_pad_copy_partial_solve_wit_3 := 
forall (target_pre: Z) (n_pre: Z) (a_pre: Z) (out_pre: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < target_pre)) (PreH2 : (n_pre <= i)) (PreH3 : (i <= target_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= target_pre)) (PreH6 : (target_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) ,
  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.seg out_pre n_pre i (zeros ((i - n_pre ))) )
  **  (IntArray.undef_seg out_pre i target_pre )
  **  (IntArray.full a_pre n_pre l )
|--
  “ (i < target_pre) ” 
  &&  “ (n_pre <= i) ” 
  &&  “ (i <= target_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= target_pre) ” 
  &&  “ (target_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) target_pre )
  **  (IntArray.seg out_pre 0 n_pre l )
  **  (IntArray.seg out_pre n_pre i (zeros ((i - n_pre ))) )
  **  (IntArray.full a_pre n_pre l )
.

(*----- Function rat_poly_neg -----*)

Definition rat_poly_neg_return_wit_1 := 
(
forall (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (1 <= n)) (PreH4 : (1 <= m)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n)) (PreH8 : ((Zlength (la_den)) = m)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((INT_MIN <= (-(Znth k la_num 0))) /\ ((-(Znth k la_num 0)) <= INT_MAX)))) ,
  (IntArray.full out_den m (poly_pad_Z (la_den) (m)) )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full out_num n (poly_neg_Z (la_num)) )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (rat_poly_neg_spec_R la_num la_den (poly_neg_Z (la_num)) la_den ) ”
  &&  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full out_num n (poly_neg_Z (la_num)) )
  **  (IntArray.full out_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
) \/
(
forall (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (1 <= n)) (PreH4 : (1 <= m)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n)) (PreH8 : ((Zlength (la_den)) = m)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((INT_MIN <= (-(Znth k la_num 0))) /\ ((-(Znth k la_num 0)) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (rat_poly_neg_spec_R la_num la_den (poly_neg_Z (la_num)) la_den ) ” 
  &&  “ ((poly_pad_Z (la_den) (m)) = la_den) ”
  &&  emp
).

Definition rat_poly_neg_return_wit_1_split_goal_1 := 
forall (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (1 <= n)) (PreH4 : (1 <= m)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n)) (PreH8 : ((Zlength (la_den)) = m)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((INT_MIN <= (-(Znth k la_num 0))) /\ ((-(Znth k la_num 0)) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (rat_poly_neg_spec_R la_num la_den (poly_neg_Z (la_num)) la_den ) ”
.

Definition rat_poly_neg_return_wit_1_split_goal_2 := 
forall (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (1 <= n)) (PreH4 : (1 <= m)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n)) (PreH8 : ((Zlength (la_den)) = m)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((INT_MIN <= (-(Znth k la_num 0))) /\ ((-(Znth k la_num 0)) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_pad_Z (la_den) (m)) = la_den) ”
.

Definition rat_poly_neg_partial_solve_wit_1_pure := 
forall (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (1 <= n)) (PreH4 : (1 <= m)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n)) (PreH8 : ((Zlength (la_den)) = m)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((INT_MIN <= (-(Znth k_2 la_num 0))) /\ ((-(Znth k_2 la_num 0)) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num n )
  **  (IntArray.undef_full out_den m )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((INT_MIN <= (-(Znth k la_num 0))) /\ ((-(Znth k la_num 0)) <= INT_MAX))) ”
.

Definition rat_poly_neg_partial_solve_wit_1_aux := 
forall (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (1 <= n)) (PreH4 : (1 <= m)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n)) (PreH8 : ((Zlength (la_den)) = m)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((INT_MIN <= (-(Znth k_2 la_num 0))) /\ ((-(Znth k_2 la_num 0)) <= INT_MAX)))) ,
  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num n )
  **  (IntArray.undef_full out_den m )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((INT_MIN <= (-(Znth k la_num 0))) /\ ((-(Znth k la_num 0)) <= INT_MAX))) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((INT_MIN <= (-(Znth k_2 la_num 0))) /\ ((-(Znth k_2 la_num 0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full out_num n )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den m )
  **  (IntArray.full a_den m la_den )
.

Definition rat_poly_neg_partial_solve_wit_1 := rat_poly_neg_partial_solve_wit_1_pure -> rat_poly_neg_partial_solve_wit_1_aux.

Definition rat_poly_neg_partial_solve_wit_2_pure := 
forall (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (1 <= n)) (PreH4 : (1 <= m)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n)) (PreH8 : ((Zlength (la_den)) = m)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((INT_MIN <= (-(Znth k la_num 0))) /\ ((-(Znth k la_num 0)) <= INT_MAX)))) ,
  (IntArray.full out_num n (poly_neg_Z (la_num)) )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den m )
  **  (IntArray.full a_den m la_den )
|--
  “ (0 <= m) ” 
  &&  “ (m <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ”
.

Definition rat_poly_neg_partial_solve_wit_2_aux := 
forall (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (1 <= n)) (PreH4 : (1 <= m)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n)) (PreH8 : ((Zlength (la_den)) = m)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((INT_MIN <= (-(Znth k la_num 0))) /\ ((-(Znth k la_num 0)) <= INT_MAX)))) ,
  (IntArray.full out_num n (poly_neg_Z (la_num)) )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den m )
  **  (IntArray.full a_den m la_den )
|--
  “ (0 <= m) ” 
  &&  “ (m <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((INT_MIN <= (-(Znth k la_num 0))) /\ ((-(Znth k la_num 0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full out_den m )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full out_num n (poly_neg_Z (la_num)) )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
.

Definition rat_poly_neg_partial_solve_wit_2 := rat_poly_neg_partial_solve_wit_2_pure -> rat_poly_neg_partial_solve_wit_2_aux.

(*----- Function rat_poly_pad -----*)

Definition rat_poly_pad_return_wit_1 := 
(
forall (target_den_deg_pre: Z) (target_num_deg_pre: Z) (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= target_num_deg_pre)) (PreH5 : (0 <= m)) (PreH6 : (m <= target_den_deg_pre)) (PreH7 : (target_num_deg_pre < INT_MAX)) (PreH8 : (target_den_deg_pre < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) ,
  (IntArray.full out_den target_den_deg_pre (poly_pad_Z (la_den) (target_den_deg_pre)) )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full out_num target_num_deg_pre (poly_pad_Z (la_num) (target_num_deg_pre)) )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> target_num_deg_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> target_den_deg_pre)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (rat_poly_pad_spec_R la_num la_den target_num_deg_pre target_den_deg_pre (poly_pad_Z (la_num) (target_num_deg_pre)) (poly_pad_Z (la_den) (target_den_deg_pre)) ) ”
  &&  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> target_num_deg_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> target_den_deg_pre)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full out_num target_num_deg_pre (poly_pad_Z (la_num) (target_num_deg_pre)) )
  **  (IntArray.full out_den target_den_deg_pre (poly_pad_Z (la_den) (target_den_deg_pre)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
) \/
(
forall (target_den_deg_pre: Z) (target_num_deg_pre: Z) (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= target_num_deg_pre)) (PreH5 : (0 <= m)) (PreH6 : (m <= target_den_deg_pre)) (PreH7 : (target_num_deg_pre < INT_MAX)) (PreH8 : (target_den_deg_pre < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) ,
  TT && emp 
|--
  “ (rat_poly_pad_spec_R la_num la_den target_num_deg_pre target_den_deg_pre (poly_pad_Z (la_num) (target_num_deg_pre)) (poly_pad_Z (la_den) (target_den_deg_pre)) ) ”
  &&  emp
).

Definition rat_poly_pad_return_wit_1_split_goal_1 := 
forall (target_den_deg_pre: Z) (target_num_deg_pre: Z) (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= target_num_deg_pre)) (PreH5 : (0 <= m)) (PreH6 : (m <= target_den_deg_pre)) (PreH7 : (target_num_deg_pre < INT_MAX)) (PreH8 : (target_den_deg_pre < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) ,
  TT && emp 
|--
  “ (rat_poly_pad_spec_R la_num la_den target_num_deg_pre target_den_deg_pre (poly_pad_Z (la_num) (target_num_deg_pre)) (poly_pad_Z (la_den) (target_den_deg_pre)) ) ”
.

Definition rat_poly_pad_partial_solve_wit_1_pure := 
forall (target_den_deg_pre: Z) (target_num_deg_pre: Z) (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= target_num_deg_pre)) (PreH5 : (0 <= m)) (PreH6 : (m <= target_den_deg_pre)) (PreH7 : (target_num_deg_pre < INT_MAX)) (PreH8 : (target_den_deg_pre < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target_den_deg" ) )) # Int  |-> target_den_deg_pre)
  **  ((( &( "target_num_deg" ) )) # Int  |-> target_num_deg_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num target_num_deg_pre )
  **  (IntArray.undef_full out_den target_den_deg_pre )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
|--
  “ (0 <= n) ” 
  &&  “ (n <= target_num_deg_pre) ” 
  &&  “ (target_num_deg_pre < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ”
.

Definition rat_poly_pad_partial_solve_wit_1_aux := 
forall (target_den_deg_pre: Z) (target_num_deg_pre: Z) (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= target_num_deg_pre)) (PreH5 : (0 <= m)) (PreH6 : (m <= target_den_deg_pre)) (PreH7 : (target_num_deg_pre < INT_MAX)) (PreH8 : (target_den_deg_pre < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) ,
  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_num target_num_deg_pre )
  **  (IntArray.undef_full out_den target_den_deg_pre )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
|--
  “ (0 <= n) ” 
  &&  “ (n <= target_num_deg_pre) ” 
  &&  “ (target_num_deg_pre < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= target_num_deg_pre) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m <= target_den_deg_pre) ” 
  &&  “ (target_num_deg_pre < INT_MAX) ” 
  &&  “ (target_den_deg_pre < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ”
  &&  (IntArray.undef_full out_num target_num_deg_pre )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_den target_den_deg_pre )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
.

Definition rat_poly_pad_partial_solve_wit_1 := rat_poly_pad_partial_solve_wit_1_pure -> rat_poly_pad_partial_solve_wit_1_aux.

Definition rat_poly_pad_partial_solve_wit_2_pure := 
forall (target_den_deg_pre: Z) (target_num_deg_pre: Z) (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= target_num_deg_pre)) (PreH5 : (0 <= m)) (PreH6 : (m <= target_den_deg_pre)) (PreH7 : (target_num_deg_pre < INT_MAX)) (PreH8 : (target_den_deg_pre < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) ,
  (IntArray.full out_num target_num_deg_pre (poly_pad_Z (la_num) (target_num_deg_pre)) )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "target_den_deg" ) )) # Int  |-> target_den_deg_pre)
  **  ((( &( "target_num_deg" ) )) # Int  |-> target_num_deg_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_den target_den_deg_pre )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
|--
  “ (0 <= m) ” 
  &&  “ (m <= target_den_deg_pre) ” 
  &&  “ (target_den_deg_pre < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ”
.

Definition rat_poly_pad_partial_solve_wit_2_aux := 
forall (target_den_deg_pre: Z) (target_num_deg_pre: Z) (a_pre: Z) (out_pre: Z) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= target_num_deg_pre)) (PreH5 : (0 <= m)) (PreH6 : (m <= target_den_deg_pre)) (PreH7 : (target_num_deg_pre < INT_MAX)) (PreH8 : (target_den_deg_pre < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) ,
  (IntArray.full out_num target_num_deg_pre (poly_pad_Z (la_num) (target_num_deg_pre)) )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  (IntArray.undef_full out_den target_den_deg_pre )
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
|--
  “ (0 <= m) ” 
  &&  “ (m <= target_den_deg_pre) ” 
  &&  “ (target_den_deg_pre < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n <= target_num_deg_pre) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m <= target_den_deg_pre) ” 
  &&  “ (target_num_deg_pre < INT_MAX) ” 
  &&  “ (target_den_deg_pre < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ”
  &&  (IntArray.undef_full out_den target_den_deg_pre )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full out_num target_num_deg_pre (poly_pad_Z (la_num) (target_num_deg_pre)) )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
.

Definition rat_poly_pad_partial_solve_wit_2 := rat_poly_pad_partial_solve_wit_2_pure -> rat_poly_pad_partial_solve_wit_2_aux.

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
Axiom proof_of_rat_poly_square_general_entail_wit_1 : rat_poly_square_general_entail_wit_1.
Axiom proof_of_rat_poly_square_general_return_wit_1 : rat_poly_square_general_return_wit_1.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_1_pure : rat_poly_square_general_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_1 : rat_poly_square_general_partial_solve_wit_1.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_2_pure : rat_poly_square_general_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_2 : rat_poly_square_general_partial_solve_wit_2.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_3_pure : rat_poly_square_general_partial_solve_wit_3_pure.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_3 : rat_poly_square_general_partial_solve_wit_3.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_4_pure : rat_poly_square_general_partial_solve_wit_4_pure.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_4 : rat_poly_square_general_partial_solve_wit_4.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_5_pure : rat_poly_square_general_partial_solve_wit_5_pure.
Axiom proof_of_rat_poly_square_general_partial_solve_wit_5 : rat_poly_square_general_partial_solve_wit_5.
Axiom proof_of_rat_poly_div_general_return_wit_1 : rat_poly_div_general_return_wit_1.
Axiom proof_of_rat_poly_div_general_partial_solve_wit_1_pure : rat_poly_div_general_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_div_general_partial_solve_wit_1 : rat_poly_div_general_partial_solve_wit_1.
Axiom proof_of_rat_poly_div_general_partial_solve_wit_2_pure : rat_poly_div_general_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_div_general_partial_solve_wit_2 : rat_poly_div_general_partial_solve_wit_2.
Axiom proof_of_poly_neg_copy_safety_wit_1 : poly_neg_copy_safety_wit_1.
Axiom proof_of_poly_neg_copy_safety_wit_2 : poly_neg_copy_safety_wit_2.
Axiom proof_of_poly_neg_copy_safety_wit_3 : poly_neg_copy_safety_wit_3.
Axiom proof_of_poly_neg_copy_entail_wit_1 : poly_neg_copy_entail_wit_1.
Axiom proof_of_poly_neg_copy_entail_wit_2 : poly_neg_copy_entail_wit_2.
Axiom proof_of_poly_neg_copy_return_wit_1 : poly_neg_copy_return_wit_1.
Axiom proof_of_poly_neg_copy_partial_solve_wit_1 : poly_neg_copy_partial_solve_wit_1.
Axiom proof_of_poly_neg_copy_partial_solve_wit_2 : poly_neg_copy_partial_solve_wit_2.
Axiom proof_of_poly_pad_copy_safety_wit_1 : poly_pad_copy_safety_wit_1.
Axiom proof_of_poly_pad_copy_safety_wit_2 : poly_pad_copy_safety_wit_2.
Axiom proof_of_poly_pad_copy_safety_wit_3 : poly_pad_copy_safety_wit_3.
Axiom proof_of_poly_pad_copy_safety_wit_4 : poly_pad_copy_safety_wit_4.
Axiom proof_of_poly_pad_copy_entail_wit_1 : poly_pad_copy_entail_wit_1.
Axiom proof_of_poly_pad_copy_entail_wit_2 : poly_pad_copy_entail_wit_2.
Axiom proof_of_poly_pad_copy_entail_wit_3 : poly_pad_copy_entail_wit_3.
Axiom proof_of_poly_pad_copy_entail_wit_4 : poly_pad_copy_entail_wit_4.
Axiom proof_of_poly_pad_copy_return_wit_1 : poly_pad_copy_return_wit_1.
Axiom proof_of_poly_pad_copy_partial_solve_wit_1 : poly_pad_copy_partial_solve_wit_1.
Axiom proof_of_poly_pad_copy_partial_solve_wit_2 : poly_pad_copy_partial_solve_wit_2.
Axiom proof_of_poly_pad_copy_partial_solve_wit_3 : poly_pad_copy_partial_solve_wit_3.
Axiom proof_of_rat_poly_neg_return_wit_1 : rat_poly_neg_return_wit_1.
Axiom proof_of_rat_poly_neg_partial_solve_wit_1_pure : rat_poly_neg_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_neg_partial_solve_wit_1 : rat_poly_neg_partial_solve_wit_1.
Axiom proof_of_rat_poly_neg_partial_solve_wit_2_pure : rat_poly_neg_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_neg_partial_solve_wit_2 : rat_poly_neg_partial_solve_wit_2.
Axiom proof_of_rat_poly_pad_return_wit_1 : rat_poly_pad_return_wit_1.
Axiom proof_of_rat_poly_pad_partial_solve_wit_1_pure : rat_poly_pad_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_pad_partial_solve_wit_1 : rat_poly_pad_partial_solve_wit_1.
Axiom proof_of_rat_poly_pad_partial_solve_wit_2_pure : rat_poly_pad_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_pad_partial_solve_wit_2 : rat_poly_pad_partial_solve_wit_2.

End VC_Correct.
