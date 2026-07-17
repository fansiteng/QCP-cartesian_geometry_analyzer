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
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function poly_add -----*)

Definition poly_add_safety_wit_1 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = n_pre)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.undef_full c_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_add_safety_wit_2 := 
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ (((Znth i l1 0) + (Znth i l2 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i l1 0) + (Znth i l2 0) )) ”
) \/
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ (((Znth i l1 0) + (Znth i l2 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i l1 0) + (Znth i l2 0) )) ”
).

Definition poly_add_safety_wit_2_split_goal_1 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ (((Znth i l1 0) + (Znth i l2 0) ) <= INT_MAX) ”
.

Definition poly_add_safety_wit_2_split_goal_2 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ ((INT_MIN) <= ((Znth i l1 0) + (Znth i l2 0) )) ”
.

Definition poly_add_safety_wit_3 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 (i + 1 ) (app (l3) ((cons (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg c_pre (i + 1 ) n_pre )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition poly_add_entail_wit_1 := 
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = n_pre)) (PreH5 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN <= ((Znth k_3 l1 0) + (Znth k_3 l2 0) )) /\ (((Znth k_3 l1 0) + (Znth k_3 l2 0) ) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.undef_full c_pre n_pre )
|--
  EX (l3: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) ))) ”
  &&  (IntArray.seg c_pre 0 0 l3 )
  **  (IntArray.undef_seg c_pre 0 n_pre )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
) \/
(
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = n_pre)) (PreH5 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN <= ((Znth k_3 l1 0) + (Znth k_3 l2 0) )) /\ (((Znth k_3 l1 0) + (Znth k_3 l2 0) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((Zlength ((@nil Z))) = 0) ”
  &&  emp
).

Definition poly_add_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = n_pre)) (PreH5 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN <= ((Znth k_3 l1 0) + (Znth k_3 l2 0) )) /\ (((Znth k_3 l1 0) + (Znth k_3 l2 0) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition poly_add_entail_wit_2 := 
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3_2: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3_2)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3_2 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 (i + 1 ) (app (l3_2) ((cons (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg c_pre (i + 1 ) n_pre )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
|--
  EX (l3: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) ))) ”
  &&  (IntArray.seg c_pre 0 (i + 1 ) l3 )
  **  (IntArray.undef_seg c_pre (i + 1 ) n_pre )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
) \/
(
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3_2: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3_2)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3_2 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  TT && emp 
|--
  “ (((Znth 0 (app (l3_2) ((cons (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth 0 l1 0) + (Znth 0 l2 0) )) /\ ((Znth ((i + 1 ) - 1 ) (app (l3_2) ((cons (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth ((i + 1 ) - 1 ) l1 0) + (Znth ((i + 1 ) - 1 ) l2 0) ))) ” 
  &&  “ ((Zlength ((app (l3_2) ((cons (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition poly_add_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3_2: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3_2)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3_2 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  TT && emp 
|--
  “ (((Znth 0 (app (l3_2) ((cons (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth 0 l1 0) + (Znth 0 l2 0) )) /\ ((Znth ((i + 1 ) - 1 ) (app (l3_2) ((cons (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth ((i + 1 ) - 1 ) l1 0) + (Znth ((i + 1 ) - 1 ) l2 0) ))) ”
.

Definition poly_add_entail_wit_2_split_goal_2 := 
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3_2: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3_2)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3_2 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  TT && emp 
|--
  “ ((Zlength ((app (l3_2) ((cons (((Znth i l1 0) + (Znth i l2 0) )) ((@nil Z))))))) = (i + 1 )) ”
.

Definition poly_add_return_wit_1 := 
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
|--
  “ (poly_add_spec_R l1 l2 (poly_add_Z (l1) (l2)) ) ”
  &&  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full c_pre n_pre (poly_add_Z (l1) (l2)) )
) \/
(
forall (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
|--
  “ (poly_add_spec_R l1 l2 (poly_add_Z (l1) (l2)) ) ”
  &&  (IntArray.full c_pre n_pre (poly_add_Z (l1) (l2)) )
).

Definition poly_add_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
|--
  “ (poly_add_spec_R l1 l2 (poly_add_Z (l1) (l2)) ) ”
.

Definition poly_add_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
|--
  (IntArray.full c_pre n_pre (poly_add_Z (l1) (l2)) )
.

Definition poly_add_partial_solve_wit_1 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) ))) ”
  &&  (((a_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i a_pre i 0 n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
  **  (IntArray.full b_pre n_pre l2 )
.

Definition poly_add_partial_solve_wit_2 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
  **  (IntArray.full b_pre n_pre l2 )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) ))) ”
  &&  (((b_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l2 0))
  **  (IntArray.missing_i b_pre i 0 n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
.

Definition poly_add_partial_solve_wit_3 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) + (Znth k l2 0) )) /\ (((Znth k l1 0) + (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) + (Znth k_2 l2 0) ))) ”
  &&  (((c_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg c_pre (i + 1 ) n_pre )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
.

(*----- Function poly_sub -----*)

Definition poly_sub_safety_wit_1 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = n_pre)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.undef_full c_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_sub_safety_wit_2 := 
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ (((Znth i l1 0) - (Znth i l2 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i l1 0) - (Znth i l2 0) )) ”
) \/
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ (((Znth i l1 0) - (Znth i l2 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i l1 0) - (Znth i l2 0) )) ”
).

Definition poly_sub_safety_wit_2_split_goal_1 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ (((Znth i l1 0) - (Znth i l2 0) ) <= INT_MAX) ”
.

Definition poly_sub_safety_wit_2_split_goal_2 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ ((INT_MIN) <= ((Znth i l1 0) - (Znth i l2 0) )) ”
.

Definition poly_sub_safety_wit_3 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 (i + 1 ) (app (l3) ((cons (((Znth i l1 0) - (Znth i l2 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg c_pre (i + 1 ) n_pre )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition poly_sub_entail_wit_1 := 
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = n_pre)) (PreH5 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN <= ((Znth k_3 l1 0) - (Znth k_3 l2 0) )) /\ (((Znth k_3 l1 0) - (Znth k_3 l2 0) ) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.undef_full c_pre n_pre )
|--
  EX (l3: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) ))) ”
  &&  (IntArray.seg c_pre 0 0 l3 )
  **  (IntArray.undef_seg c_pre 0 n_pre )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
) \/
(
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = n_pre)) (PreH5 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN <= ((Znth k_3 l1 0) - (Znth k_3 l2 0) )) /\ (((Znth k_3 l1 0) - (Znth k_3 l2 0) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((Zlength ((@nil Z))) = 0) ”
  &&  emp
).

Definition poly_sub_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = n_pre)) (PreH5 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN <= ((Znth k_3 l1 0) - (Znth k_3 l2 0) )) /\ (((Znth k_3 l1 0) - (Znth k_3 l2 0) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition poly_sub_entail_wit_2 := 
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3_2: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3_2)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3_2 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 (i + 1 ) (app (l3_2) ((cons (((Znth i l1 0) - (Znth i l2 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg c_pre (i + 1 ) n_pre )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
|--
  EX (l3: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) ))) ”
  &&  (IntArray.seg c_pre 0 (i + 1 ) l3 )
  **  (IntArray.undef_seg c_pre (i + 1 ) n_pre )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
) \/
(
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3_2: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3_2)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3_2 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  TT && emp 
|--
  “ (((Znth 0 (app (l3_2) ((cons (((Znth i l1 0) - (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth 0 l1 0) - (Znth 0 l2 0) )) /\ ((Znth ((i + 1 ) - 1 ) (app (l3_2) ((cons (((Znth i l1 0) - (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth ((i + 1 ) - 1 ) l1 0) - (Znth ((i + 1 ) - 1 ) l2 0) ))) ” 
  &&  “ ((Zlength ((app (l3_2) ((cons (((Znth i l1 0) - (Znth i l2 0) )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition poly_sub_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3_2: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3_2)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3_2 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  TT && emp 
|--
  “ (((Znth 0 (app (l3_2) ((cons (((Znth i l1 0) - (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth 0 l1 0) - (Znth 0 l2 0) )) /\ ((Znth ((i + 1 ) - 1 ) (app (l3_2) ((cons (((Znth i l1 0) - (Znth i l2 0) )) ((@nil Z))))) 0) = ((Znth ((i + 1 ) - 1 ) l1 0) - (Znth ((i + 1 ) - 1 ) l2 0) ))) ”
.

Definition poly_sub_entail_wit_2_split_goal_2 := 
forall (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3_2: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3_2)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3_2 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  TT && emp 
|--
  “ ((Zlength ((app (l3_2) ((cons (((Znth i l1 0) - (Znth i l2 0) )) ((@nil Z))))))) = (i + 1 )) ”
.

Definition poly_sub_return_wit_1 := 
(
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
|--
  “ (poly_sub_spec_R l1 l2 (poly_sub_Z (l1) (l2)) ) ”
  &&  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full c_pre n_pre (poly_sub_Z (l1) (l2)) )
) \/
(
forall (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
|--
  “ (poly_sub_spec_R l1 l2 (poly_sub_Z (l1) (l2)) ) ”
  &&  (IntArray.full c_pre n_pre (poly_sub_Z (l1) (l2)) )
).

Definition poly_sub_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
|--
  “ (poly_sub_spec_R l1 l2 (poly_sub_Z (l1) (l2)) ) ”
.

Definition poly_sub_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
|--
  (IntArray.full c_pre n_pre (poly_sub_Z (l1) (l2)) )
.

Definition poly_sub_partial_solve_wit_1 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre n_pre l2 )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) ))) ”
  &&  (((a_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i a_pre i 0 n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
  **  (IntArray.full b_pre n_pre l2 )
.

Definition poly_sub_partial_solve_wit_2 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
  **  (IntArray.full b_pre n_pre l2 )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) ))) ”
  &&  (((b_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l2 0))
  **  (IntArray.missing_i b_pre i 0 n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
.

Definition poly_sub_partial_solve_wit_3 := 
forall (n_pre: Z) (b_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (l3: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = n_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX)))) (PreH7 : ((Zlength (l3)) = i)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) )))) ,
  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
  **  (IntArray.undef_seg c_pre i n_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN <= ((Znth k l1 0) - (Znth k l2 0) )) /\ (((Znth k l1 0) - (Znth k l2 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength (l3)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth k_2 l3 0) = ((Znth k_2 l1 0) - (Znth k_2 l2 0) ))) ”
  &&  (((c_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg c_pre (i + 1 ) n_pre )
  **  (IntArray.full b_pre n_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.seg c_pre 0 i l3 )
.

(*----- Function poly_mul -----*)

Definition poly_mul_safety_wit_1 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH7 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i l1 0) * (Znth j l2 0) )) /\ (((Znth i l1 0) * (Znth j l2 0) ) <= INT_MAX)))) (PreH8 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.undef_full c_pre ((n_pre + m_pre ) - 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_mul_safety_wit_2 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = m_pre)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH9 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH10 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.seg c_pre 0 i (zeros (i)) )
  **  (IntArray.undef_seg c_pre i ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ (((n_pre + m_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n_pre + m_pre ) - 1 )) ”
.

Definition poly_mul_safety_wit_3 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = m_pre)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH9 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH10 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.seg c_pre 0 i (zeros (i)) )
  **  (IntArray.undef_seg c_pre i ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ ((n_pre + m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre + m_pre )) ”
.

Definition poly_mul_safety_wit_4 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH3 : ((Zlength (l1)) = n_pre)) (PreH4 : ((Zlength (l2)) = m_pre)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH9 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH10 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.seg c_pre 0 i (zeros (i)) )
  **  (IntArray.undef_seg c_pre i ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_mul_safety_wit_5 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.seg c_pre 0 i (zeros (i)) )
  **  (IntArray.undef_seg c_pre i ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_mul_safety_wit_6 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.seg c_pre 0 (i + 1 ) (app ((zeros (i))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg c_pre (i + 1 ) ((n_pre + m_pre ) - 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition poly_mul_safety_wit_7 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.seg c_pre 0 i (zeros (i)) )
  **  (IntArray.undef_seg c_pre i ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_mul_safety_wit_8 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_prefix_Z (l1) (l2) (i)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_mul_safety_wit_9 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
|--
  “ ((i + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + j )) ”
.

Definition poly_mul_safety_wit_10 := 
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) )) ”
) \/
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) )) ”
).

Definition poly_mul_safety_wit_10_split_goal_1 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) ) <= INT_MAX) ”
.

Definition poly_mul_safety_wit_10_split_goal_2 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ ((INT_MIN) <= ((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) )) ”
.

Definition poly_mul_safety_wit_11 := 
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (((Znth i l1 0) * (Znth j l2 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i l1 0) * (Znth j l2 0) )) ”
) \/
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (((Znth i l1 0) * (Znth j l2 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i l1 0) * (Znth j l2 0) )) ”
).

Definition poly_mul_safety_wit_11_split_goal_1 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ (((Znth i l1 0) * (Znth j l2 0) ) <= INT_MAX) ”
.

Definition poly_mul_safety_wit_11_split_goal_2 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ ((INT_MIN) <= ((Znth i l1 0) * (Znth j l2 0) )) ”
.

Definition poly_mul_safety_wit_12 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
|--
  “ ((i + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + j )) ”
.

Definition poly_mul_safety_wit_13 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (replace_Znth ((i + j )) (((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) )) ((poly_mul_cell_prefix_Z (l1) (l2) (i) (j)))) )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition poly_mul_safety_wit_14 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "c" ) )) # Ptr  |-> c_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition poly_mul_entail_wit_1 := 
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH7 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i l1 0) * (Znth j l2 0) )) /\ (((Znth i l1 0) * (Znth j l2 0) ) <= INT_MAX)))) (PreH8 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.undef_full c_pre ((n_pre + m_pre ) - 1 ) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.seg c_pre 0 0 (zeros (0)) )
  **  (IntArray.undef_seg c_pre 0 ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
) \/
(
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH7 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i l1 0) * (Znth j l2 0) )) /\ (((Znth i l1 0) * (Znth j l2 0) ) <= INT_MAX)))) (PreH8 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ ((zeros (0)) = (@nil Z)) ”
  &&  emp
).

Definition poly_mul_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH7 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i l1 0) * (Znth j l2 0) )) /\ (((Znth i l1 0) * (Znth j l2 0) ) <= INT_MAX)))) (PreH8 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
.

Definition poly_mul_entail_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH7 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i l1 0) * (Znth j l2 0) )) /\ (((Znth i l1 0) * (Znth j l2 0) ) <= INT_MAX)))) (PreH8 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ”
.

Definition poly_mul_entail_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH7 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i l1 0) * (Znth j l2 0) )) /\ (((Znth i l1 0) * (Znth j l2 0) ) <= INT_MAX)))) (PreH8 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i_2) (j_2)) 0) + ((Znth i_2 l1 0) * (Znth j_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((zeros (0)) = (@nil Z)) ”
.

Definition poly_mul_entail_wit_2 := 
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.seg c_pre 0 (i + 1 ) (app ((zeros (i))) ((cons (0) ((@nil Z))))) )
  **  (IntArray.undef_seg c_pre (i + 1 ) ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.seg c_pre 0 (i + 1 ) (zeros ((i + 1 ))) )
  **  (IntArray.undef_seg c_pre (i + 1 ) ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
) \/
(
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((app ((zeros (i))) ((cons (0) ((@nil Z))))) = (zeros ((i + 1 )))) ”
  &&  emp
).

Definition poly_mul_entail_wit_2_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((app ((zeros (i))) ((cons (0) ((@nil Z))))) = (zeros ((i + 1 )))) ”
.

Definition poly_mul_entail_wit_3 := 
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.seg c_pre 0 i (zeros (i)) )
  **  (IntArray.undef_seg c_pre i ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_prefix_Z (l1) (l2) (0)) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.seg c_pre 0 i (zeros (i)) )
|--
  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ”
  &&  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_prefix_Z (l1) (l2) (0)) )
).

Definition poly_mul_entail_wit_3_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.seg c_pre 0 i (zeros (i)) )
|--
  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
.

Definition poly_mul_entail_wit_3_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.seg c_pre 0 i (zeros (i)) )
|--
  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ”
.

Definition poly_mul_entail_wit_3_split_goal_spatial := 
forall (m_pre: Z) (n_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.seg c_pre 0 i (zeros (i)) )
|--
  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_prefix_Z (l1) (l2) (0)) )
.

Definition poly_mul_entail_wit_4 := 
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_prefix_Z (l1) (l2) (i)) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (i + 0 )) ” 
  &&  “ ((i + 0 ) <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (0)) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ ((poly_mul_prefix_Z (l1) (l2) (i)) = (poly_mul_cell_prefix_Z (l1) (l2) (i) (0))) ”
  &&  emp
).

Definition poly_mul_entail_wit_4_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
.

Definition poly_mul_entail_wit_4_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ”
.

Definition poly_mul_entail_wit_4_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_prefix_Z (l1) (l2) (i)) = (poly_mul_cell_prefix_Z (l1) (l2) (i) (0))) ”
.

Definition poly_mul_entail_wit_5 := 
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (replace_Znth ((i + j )) (((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) )) ((poly_mul_cell_prefix_Z (l1) (l2) (i) (j)))) )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
|--
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (i + (j + 1 ) )) ” 
  &&  “ ((i + (j + 1 ) ) <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) ((j + 1 ))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((replace_Znth ((i + j )) (((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) )) ((poly_mul_cell_prefix_Z (l1) (l2) (i) (j)))) = (poly_mul_cell_prefix_Z (l1) (l2) (i) ((j + 1 )))) ”
  &&  emp
).

Definition poly_mul_entail_wit_5_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((replace_Znth ((i + j )) (((Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0) + ((Znth i l1 0) * (Znth j l2 0) ) )) ((poly_mul_cell_prefix_Z (l1) (l2) (i) (j)))) = (poly_mul_cell_prefix_Z (l1) (l2) (i) ((j + 1 )))) ”
.

Definition poly_mul_entail_wit_6 := 
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_prefix_Z (l1) (l2) ((i + 1 ))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ ((poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) = (poly_mul_prefix_Z (l1) (l2) ((i + 1 )))) ”
  &&  emp
).

Definition poly_mul_entail_wit_6_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
.

Definition poly_mul_entail_wit_6_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ”
.

Definition poly_mul_entail_wit_6_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k_2 (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0_3: Z) , forall (j0_3: Z) , (((((0 <= i0_3) /\ (i0_3 < n_pre)) /\ (0 <= j0_3)) /\ (j0_3 < m_pre)) -> ((INT_MIN <= ((Znth i0_3 l1 0) * (Znth j0_3 l2 0) )) /\ (((Znth i0_3 l1 0) * (Znth j0_3 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_4: Z) , forall (j0_4: Z) , (((((0 <= i0_4) /\ (i0_4 < n_pre)) /\ (0 <= j0_4)) /\ (j0_4 < m_pre)) -> ((INT_MIN <= ((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) )) /\ (((Znth (i0_4 + j0_4 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_4) (j0_4)) 0) + ((Znth i0_4 l1 0) * (Znth j0_4 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) = (poly_mul_prefix_Z (l1) (l2) ((i + 1 )))) ”
.

Definition poly_mul_return_wit_1 := 
(
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_prefix_Z (l1) (l2) (i)) )
|--
  “ (poly_mul_spec_R l1 l2 (poly_mul_Z (l1) (l2)) ) ”
  &&  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (l1) (l2)) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_mul_spec_R l1 l2 (poly_mul_Z (l1) (l2)) ) ” 
  &&  “ ((poly_mul_prefix_Z (l1) (l2) (i)) = (poly_mul_Z (l1) (l2))) ”
  &&  emp
).

Definition poly_mul_return_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_mul_spec_R l1 l2 (poly_mul_Z (l1) (l2)) ) ”
.

Definition poly_mul_return_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_prefix_Z (l1) (l2) (i)) = (poly_mul_Z (l1) (l2))) ”
.

Definition poly_mul_partial_solve_wit_1 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (PreH1 : (i < ((n_pre + m_pre ) - 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i <= ((n_pre + m_pre ) - 1 ))) (PreH4 : ((Zlength (l1)) = n_pre)) (PreH5 : ((Zlength (l2)) = m_pre)) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH10 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH11 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.seg c_pre 0 i (zeros (i)) )
  **  (IntArray.undef_seg c_pre i ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ (i < ((n_pre + m_pre ) - 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (((c_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg c_pre (i + 1 ) ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.seg c_pre 0 i (zeros (i)) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
.

Definition poly_mul_partial_solve_wit_2 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
|--
  “ (j < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (i + j )) ” 
  &&  “ ((i + j ) <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (((c_pre + ((i + j ) * sizeof(INT) ) )) # Int  |-> (Znth (i + j ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) 0))
  **  (IntArray.missing_i c_pre (i + j ) 0 ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
.

Definition poly_mul_partial_solve_wit_3 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ (j < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (i + j )) ” 
  &&  “ ((i + j ) <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (((a_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l1 0))
  **  (IntArray.missing_i a_pre i 0 n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  (IntArray.full b_pre m_pre l2 )
.

Definition poly_mul_partial_solve_wit_4 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  (IntArray.full b_pre m_pre l2 )
|--
  “ (j < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (i + j )) ” 
  &&  “ ((i + j ) <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (((b_pre + (j * sizeof(INT) ) )) # Int  |-> (Znth j l2 0))
  **  (IntArray.missing_i b_pre j 0 m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
.

Definition poly_mul_partial_solve_wit_5 := 
forall (m_pre: Z) (b_pre: Z) (n_pre: Z) (a_pre: Z) (c_pre: Z) (l2: (@list Z)) (l1: (@list Z)) (i: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= m_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= (i + j ))) (PreH7 : ((i + j ) <= ((n_pre + m_pre ) - 1 ))) (PreH8 : ((Zlength (l1)) = n_pre)) (PreH9 : ((Zlength (l2)) = m_pre)) (PreH10 : (1 <= n_pre)) (PreH11 : (1 <= m_pre)) (PreH12 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX)))) (PreH14 : forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX)))) (PreH15 : forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
  **  (IntArray.full c_pre ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
|--
  “ (j < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (i + j )) ” 
  &&  “ ((i + j ) <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength (l1)) = n_pre) ” 
  &&  “ ((Zlength (l2)) = m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (l1) (l2)) 0)) /\ ((Znth k (poly_mul_Z (l1) (l2)) 0) <= INT_MAX))) ” 
  &&  “ forall (i0: Z) , forall (j0: Z) , (((((0 <= i0) /\ (i0 < n_pre)) /\ (0 <= j0)) /\ (j0 < m_pre)) -> ((INT_MIN <= ((Znth i0 l1 0) * (Znth j0 l2 0) )) /\ (((Znth i0 l1 0) * (Znth j0 l2 0) ) <= INT_MAX))) ” 
  &&  “ forall (i0_2: Z) , forall (j0_2: Z) , (((((0 <= i0_2) /\ (i0_2 < n_pre)) /\ (0 <= j0_2)) /\ (j0_2 < m_pre)) -> ((INT_MIN <= ((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) )) /\ (((Znth (i0_2 + j0_2 ) (poly_mul_cell_prefix_Z (l1) (l2) (i0_2) (j0_2)) 0) + ((Znth i0_2 l1 0) * (Znth j0_2 l2 0) ) ) <= INT_MAX))) ”
  &&  (((c_pre + ((i + j ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i c_pre (i + j ) 0 ((n_pre + m_pre ) - 1 ) (poly_mul_cell_prefix_Z (l1) (l2) (i) (j)) )
  **  (IntArray.full b_pre m_pre l2 )
  **  (IntArray.full a_pre n_pre l1 )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_poly_add_safety_wit_1 : poly_add_safety_wit_1.
Axiom proof_of_poly_add_safety_wit_2 : poly_add_safety_wit_2.
Axiom proof_of_poly_add_safety_wit_3 : poly_add_safety_wit_3.
Axiom proof_of_poly_add_entail_wit_1 : poly_add_entail_wit_1.
Axiom proof_of_poly_add_entail_wit_2 : poly_add_entail_wit_2.
Axiom proof_of_poly_add_return_wit_1 : poly_add_return_wit_1.
Axiom proof_of_poly_add_partial_solve_wit_1 : poly_add_partial_solve_wit_1.
Axiom proof_of_poly_add_partial_solve_wit_2 : poly_add_partial_solve_wit_2.
Axiom proof_of_poly_add_partial_solve_wit_3 : poly_add_partial_solve_wit_3.
Axiom proof_of_poly_sub_safety_wit_1 : poly_sub_safety_wit_1.
Axiom proof_of_poly_sub_safety_wit_2 : poly_sub_safety_wit_2.
Axiom proof_of_poly_sub_safety_wit_3 : poly_sub_safety_wit_3.
Axiom proof_of_poly_sub_entail_wit_1 : poly_sub_entail_wit_1.
Axiom proof_of_poly_sub_entail_wit_2 : poly_sub_entail_wit_2.
Axiom proof_of_poly_sub_return_wit_1 : poly_sub_return_wit_1.
Axiom proof_of_poly_sub_partial_solve_wit_1 : poly_sub_partial_solve_wit_1.
Axiom proof_of_poly_sub_partial_solve_wit_2 : poly_sub_partial_solve_wit_2.
Axiom proof_of_poly_sub_partial_solve_wit_3 : poly_sub_partial_solve_wit_3.
Axiom proof_of_poly_mul_safety_wit_1 : poly_mul_safety_wit_1.
Axiom proof_of_poly_mul_safety_wit_2 : poly_mul_safety_wit_2.
Axiom proof_of_poly_mul_safety_wit_3 : poly_mul_safety_wit_3.
Axiom proof_of_poly_mul_safety_wit_4 : poly_mul_safety_wit_4.
Axiom proof_of_poly_mul_safety_wit_5 : poly_mul_safety_wit_5.
Axiom proof_of_poly_mul_safety_wit_6 : poly_mul_safety_wit_6.
Axiom proof_of_poly_mul_safety_wit_7 : poly_mul_safety_wit_7.
Axiom proof_of_poly_mul_safety_wit_8 : poly_mul_safety_wit_8.
Axiom proof_of_poly_mul_safety_wit_9 : poly_mul_safety_wit_9.
Axiom proof_of_poly_mul_safety_wit_10 : poly_mul_safety_wit_10.
Axiom proof_of_poly_mul_safety_wit_11 : poly_mul_safety_wit_11.
Axiom proof_of_poly_mul_safety_wit_12 : poly_mul_safety_wit_12.
Axiom proof_of_poly_mul_safety_wit_13 : poly_mul_safety_wit_13.
Axiom proof_of_poly_mul_safety_wit_14 : poly_mul_safety_wit_14.
Axiom proof_of_poly_mul_entail_wit_1 : poly_mul_entail_wit_1.
Axiom proof_of_poly_mul_entail_wit_2 : poly_mul_entail_wit_2.
Axiom proof_of_poly_mul_entail_wit_3 : poly_mul_entail_wit_3.
Axiom proof_of_poly_mul_entail_wit_4 : poly_mul_entail_wit_4.
Axiom proof_of_poly_mul_entail_wit_5 : poly_mul_entail_wit_5.
Axiom proof_of_poly_mul_entail_wit_6 : poly_mul_entail_wit_6.
Axiom proof_of_poly_mul_return_wit_1 : poly_mul_return_wit_1.
Axiom proof_of_poly_mul_partial_solve_wit_1 : poly_mul_partial_solve_wit_1.
Axiom proof_of_poly_mul_partial_solve_wit_2 : poly_mul_partial_solve_wit_2.
Axiom proof_of_poly_mul_partial_solve_wit_3 : poly_mul_partial_solve_wit_3.
Axiom proof_of_poly_mul_partial_solve_wit_4 : poly_mul_partial_solve_wit_4.
Axiom proof_of_poly_mul_partial_solve_wit_5 : poly_mul_partial_solve_wit_5.

End VC_Correct.
