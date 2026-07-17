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

(*----- Function poly_frac_add -----*)

Definition poly_frac_add_safety_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (((n_pre + m_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n_pre + m_pre ) - 1 )) ”
.

Definition poly_frac_add_safety_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((n_pre + m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre + m_pre )) ”
.

Definition poly_frac_add_safety_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_add_return_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_den_pre ((m_pre + m_pre ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_num_pre n_pre la_num )
|--
  “ (poly_frac_add_spec_R la_num la_den lb_num lb_den (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_add_den_Z (la_den) (lb_den)) ) ”
  &&  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full out_den_pre ((m_pre + m_pre ) - 1 ) (poly_frac_add_den_Z (la_den) (lb_den)) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_add_spec_R la_num la_den lb_num lb_den (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_add_den_Z (la_den) (lb_den)) ) ” 
  &&  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_add_den_Z (la_den) (lb_den))) ” 
  &&  “ ((poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) = (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den))) ”
  &&  emp
).

Definition poly_frac_add_return_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_add_spec_R la_num la_den lb_num lb_den (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_add_den_Z (la_den) (lb_den)) ) ”
.

Definition poly_frac_add_return_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_add_den_Z (la_den) (lb_den))) ”
.

Definition poly_frac_add_return_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) = (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den))) ”
.

Definition poly_frac_add_partial_solve_wit_1_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : ((Zlength (la_num)) = n_pre)) (PreH6 : ((Zlength (lb_num)) = n_pre)) (PreH7 : ((Zlength (la_den)) = m_pre)) (PreH8 : ((Zlength (lb_den)) = m_pre)) (PreH9 : (poly_nonzero_Z la_den )) (PreH10 : (poly_nonzero_Z lb_den )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH12 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH13 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_add_partial_solve_wit_1_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_1_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_1_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : ((Zlength (la_num)) = n_pre)) (PreH6 : ((Zlength (lb_num)) = n_pre)) (PreH7 : ((Zlength (la_den)) = m_pre)) (PreH8 : ((Zlength (lb_den)) = m_pre)) (PreH9 : (poly_nonzero_Z la_den )) (PreH10 : (poly_nonzero_Z lb_den )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH12 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH13 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
.

Definition poly_frac_add_partial_solve_wit_1 := poly_frac_add_partial_solve_wit_1_pure -> poly_frac_add_partial_solve_wit_1_aux.

Definition poly_frac_add_partial_solve_wit_2_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (1 <= n_pre)) (PreH3 : (1 <= m_pre)) (PreH4 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : ((Zlength (la_num)) = n_pre)) (PreH7 : ((Zlength (lb_num)) = n_pre)) (PreH8 : ((Zlength (la_den)) = m_pre)) (PreH9 : ((Zlength (lb_den)) = m_pre)) (PreH10 : (poly_nonzero_Z la_den )) (PreH11 : (poly_nonzero_Z lb_den )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH13 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH14 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_add_partial_solve_wit_2_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_2_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_2_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (1 <= n_pre)) (PreH3 : (1 <= m_pre)) (PreH4 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : ((Zlength (la_num)) = n_pre)) (PreH7 : ((Zlength (lb_num)) = n_pre)) (PreH8 : ((Zlength (la_den)) = m_pre)) (PreH9 : ((Zlength (lb_den)) = m_pre)) (PreH10 : (poly_nonzero_Z la_den )) (PreH11 : (poly_nonzero_Z lb_den )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH13 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH14 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
.

Definition poly_frac_add_partial_solve_wit_2 := poly_frac_add_partial_solve_wit_2_pure -> poly_frac_add_partial_solve_wit_2_aux.

Definition poly_frac_add_partial_solve_wit_3_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (0 <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n_pre + m_pre ) - 1 )) ”
).

Definition poly_frac_add_partial_solve_wit_3_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
.

Definition poly_frac_add_partial_solve_wit_3_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
.

Definition poly_frac_add_partial_solve_wit_3_pure_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n_pre + m_pre ) - 1 )) ”
.

Definition poly_frac_add_partial_solve_wit_3_pure_split_goal_4 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n_pre + m_pre ) - 1 )) ”
.

Definition poly_frac_add_partial_solve_wit_3_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (0 <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) ) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
.

Definition poly_frac_add_partial_solve_wit_3 := poly_frac_add_partial_solve_wit_3_pure -> poly_frac_add_partial_solve_wit_3_aux.

Definition poly_frac_add_partial_solve_wit_4_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH2 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH3 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH4 : (1 <= n_pre)) (PreH5 : (1 <= m_pre)) (PreH6 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n_pre)) (PreH9 : ((Zlength (lb_num)) = n_pre)) (PreH10 : ((Zlength (la_den)) = m_pre)) (PreH11 : ((Zlength (lb_den)) = m_pre)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= m_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH6 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH7 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH8 : (1 <= n_pre)) (PreH9 : (1 <= m_pre)) (PreH10 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n_pre)) (PreH13 : ((Zlength (lb_num)) = n_pre)) (PreH14 : ((Zlength (la_den)) = m_pre)) (PreH15 : ((Zlength (lb_den)) = m_pre)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_add_partial_solve_wit_4_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH6 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH7 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH8 : (1 <= n_pre)) (PreH9 : (1 <= m_pre)) (PreH10 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n_pre)) (PreH13 : ((Zlength (lb_num)) = n_pre)) (PreH14 : ((Zlength (la_den)) = m_pre)) (PreH15 : ((Zlength (lb_den)) = m_pre)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_4_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH6 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH7 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH8 : (1 <= n_pre)) (PreH9 : (1 <= m_pre)) (PreH10 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n_pre)) (PreH13 : ((Zlength (lb_num)) = n_pre)) (PreH14 : ((Zlength (la_den)) = m_pre)) (PreH15 : ((Zlength (lb_den)) = m_pre)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_4_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH2 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH3 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH4 : (1 <= n_pre)) (PreH5 : (1 <= m_pre)) (PreH6 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n_pre)) (PreH9 : ((Zlength (lb_num)) = n_pre)) (PreH10 : ((Zlength (la_den)) = m_pre)) (PreH11 : ((Zlength (lb_den)) = m_pre)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= m_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) ) ” 
  &&  “ (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) ) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_num_pre n_pre la_num )
.

Definition poly_frac_add_partial_solve_wit_4 := poly_frac_add_partial_solve_wit_4_pure -> poly_frac_add_partial_solve_wit_4_aux.

(*----- Function poly_frac_sub -----*)

Definition poly_frac_sub_safety_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (((n_pre + m_pre ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n_pre + m_pre ) - 1 )) ”
.

Definition poly_frac_sub_safety_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((n_pre + m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre + m_pre )) ”
.

Definition poly_frac_sub_safety_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_sub_return_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_den_pre ((m_pre + m_pre ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_num_pre n_pre la_num )
|--
  “ (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) ) ”
  &&  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full out_den_pre ((m_pre + m_pre ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) ) ” 
  &&  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_sub_den_Z (la_den) (lb_den))) ” 
  &&  “ ((poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) = (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den))) ”
  &&  emp
).

Definition poly_frac_sub_return_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) ) ”
.

Definition poly_frac_sub_return_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_sub_den_Z (la_den) (lb_den))) ”
.

Definition poly_frac_sub_return_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) = (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den))) ”
.

Definition poly_frac_sub_partial_solve_wit_1_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : ((Zlength (la_num)) = n_pre)) (PreH6 : ((Zlength (lb_num)) = n_pre)) (PreH7 : ((Zlength (la_den)) = m_pre)) (PreH8 : ((Zlength (lb_den)) = m_pre)) (PreH9 : (poly_nonzero_Z la_den )) (PreH10 : (poly_nonzero_Z lb_den )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH12 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH13 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_sub_partial_solve_wit_1_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_1_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_1_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : ((Zlength (la_num)) = n_pre)) (PreH6 : ((Zlength (lb_num)) = n_pre)) (PreH7 : ((Zlength (la_den)) = m_pre)) (PreH8 : ((Zlength (lb_den)) = m_pre)) (PreH9 : (poly_nonzero_Z la_den )) (PreH10 : (poly_nonzero_Z lb_den )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH12 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH13 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full tmp1_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
.

Definition poly_frac_sub_partial_solve_wit_1 := poly_frac_sub_partial_solve_wit_1_pure -> poly_frac_sub_partial_solve_wit_1_aux.

Definition poly_frac_sub_partial_solve_wit_2_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (1 <= n_pre)) (PreH3 : (1 <= m_pre)) (PreH4 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : ((Zlength (la_num)) = n_pre)) (PreH7 : ((Zlength (lb_num)) = n_pre)) (PreH8 : ((Zlength (la_den)) = m_pre)) (PreH9 : ((Zlength (lb_den)) = m_pre)) (PreH10 : (poly_nonzero_Z la_den )) (PreH11 : (poly_nonzero_Z lb_den )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH13 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH14 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_sub_partial_solve_wit_2_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_2_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_2_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (1 <= n_pre)) (PreH3 : (1 <= m_pre)) (PreH4 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : ((Zlength (la_num)) = n_pre)) (PreH7 : ((Zlength (lb_num)) = n_pre)) (PreH8 : ((Zlength (la_den)) = m_pre)) (PreH9 : ((Zlength (lb_den)) = m_pre)) (PreH10 : (poly_nonzero_Z la_den )) (PreH11 : (poly_nonzero_Z lb_den )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH13 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH14 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.undef_full tmp2_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
.

Definition poly_frac_sub_partial_solve_wit_2 := poly_frac_sub_partial_solve_wit_2_pure -> poly_frac_sub_partial_solve_wit_2_aux.

Definition poly_frac_sub_partial_solve_wit_3_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (0 <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n_pre + m_pre ) - 1 )) ”
).

Definition poly_frac_sub_partial_solve_wit_3_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
.

Definition poly_frac_sub_partial_solve_wit_3_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
.

Definition poly_frac_sub_partial_solve_wit_3_pure_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n_pre + m_pre ) - 1 )) ”
.

Definition poly_frac_sub_partial_solve_wit_3_pure_split_goal_4 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH6 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH7 : (1 <= n_pre)) (PreH8 : (1 <= m_pre)) (PreH9 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n_pre)) (PreH12 : ((Zlength (lb_num)) = n_pre)) (PreH13 : ((Zlength (la_den)) = m_pre)) (PreH14 : ((Zlength (lb_den)) = m_pre)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n_pre + m_pre ) - 1 )) ”
.

Definition poly_frac_sub_partial_solve_wit_3_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH20 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (0 <= ((n_pre + m_pre ) - 1 )) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n_pre + m_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) ) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
.

Definition poly_frac_sub_partial_solve_wit_3 := poly_frac_sub_partial_solve_wit_3_pure -> poly_frac_sub_partial_solve_wit_3_aux.

Definition poly_frac_sub_partial_solve_wit_4_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH2 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH3 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH4 : (1 <= n_pre)) (PreH5 : (1 <= m_pre)) (PreH6 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n_pre)) (PreH9 : ((Zlength (lb_num)) = n_pre)) (PreH10 : ((Zlength (la_den)) = m_pre)) (PreH11 : ((Zlength (lb_den)) = m_pre)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= m_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH6 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH7 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH8 : (1 <= n_pre)) (PreH9 : (1 <= m_pre)) (PreH10 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n_pre)) (PreH13 : ((Zlength (lb_num)) = n_pre)) (PreH14 : ((Zlength (la_den)) = m_pre)) (PreH15 : ((Zlength (lb_den)) = m_pre)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_sub_partial_solve_wit_4_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH6 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH7 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH8 : (1 <= n_pre)) (PreH9 : (1 <= m_pre)) (PreH10 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n_pre)) (PreH13 : ((Zlength (lb_num)) = n_pre)) (PreH14 : ((Zlength (la_den)) = m_pre)) (PreH15 : ((Zlength (lb_den)) = m_pre)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_4_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH6 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH7 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH8 : (1 <= n_pre)) (PreH9 : (1 <= m_pre)) (PreH10 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH11 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n_pre)) (PreH13 : ((Zlength (lb_num)) = n_pre)) (PreH14 : ((Zlength (la_den)) = m_pre)) (PreH15 : ((Zlength (lb_den)) = m_pre)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_4_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH2 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH3 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH4 : (1 <= n_pre)) (PreH5 : (1 <= m_pre)) (PreH6 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n_pre)) (PreH9 : ((Zlength (lb_num)) = n_pre)) (PreH10 : ((Zlength (la_den)) = m_pre)) (PreH11 : ((Zlength (lb_den)) = m_pre)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= m_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) ) ” 
  &&  “ (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) ) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m_pre)) /\ (0 <= j_7)) /\ (j_7 < m_pre)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m_pre)) /\ (0 <= j_8)) /\ (j_8 < m_pre)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
  **  (IntArray.full tmp1_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full a_num_pre n_pre la_num )
.

Definition poly_frac_sub_partial_solve_wit_4 := poly_frac_sub_partial_solve_wit_4_pure -> poly_frac_sub_partial_solve_wit_4_aux.

(*----- Function poly_frac_mul -----*)

Definition poly_frac_mul_return_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_den_pre ((m_pre + m_pre ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full out_num_pre ((n_pre + n_pre ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
|--
  “ (poly_frac_mul_spec_R la_num la_den lb_num lb_den (poly_frac_mul_num_Z (la_num) (lb_num)) (poly_frac_mul_den_Z (la_den) (lb_den)) ) ”
  &&  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_num_pre ((n_pre + n_pre ) - 1 ) (poly_frac_mul_num_Z (la_num) (lb_num)) )
  **  (IntArray.full out_den_pre ((m_pre + m_pre ) - 1 ) (poly_frac_mul_den_Z (la_den) (lb_den)) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_mul_spec_R la_num la_den lb_num lb_den (poly_frac_mul_num_Z (la_num) (lb_num)) (poly_frac_mul_den_Z (la_den) (lb_den)) ) ” 
  &&  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_mul_den_Z (la_den) (lb_den))) ” 
  &&  “ ((poly_mul_Z (la_num) (lb_num)) = (poly_frac_mul_num_Z (la_num) (lb_num))) ”
  &&  emp
).

Definition poly_frac_mul_return_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_mul_spec_R la_num la_den lb_num lb_den (poly_frac_mul_num_Z (la_num) (lb_num)) (poly_frac_mul_den_Z (la_den) (lb_den)) ) ”
.

Definition poly_frac_mul_return_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_mul_den_Z (la_den) (lb_den))) ”
.

Definition poly_frac_mul_return_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH14 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH15 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_num) (lb_num)) = (poly_frac_mul_num_Z (la_num) (lb_num))) ”
.

Definition poly_frac_mul_partial_solve_wit_1_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH4 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : ((Zlength (la_num)) = n_pre)) (PreH6 : ((Zlength (lb_num)) = n_pre)) (PreH7 : ((Zlength (la_den)) = m_pre)) (PreH8 : ((Zlength (lb_den)) = m_pre)) (PreH9 : (poly_nonzero_Z la_den )) (PreH10 : (poly_nonzero_Z lb_den )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH12 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH13 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + n_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (((n_pre + n_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + n_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX))) ”
).

Definition poly_frac_mul_partial_solve_wit_1_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + n_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_mul_partial_solve_wit_1_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + n_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX))) ”
.

Definition poly_frac_mul_partial_solve_wit_1_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH4 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : ((Zlength (la_num)) = n_pre)) (PreH6 : ((Zlength (lb_num)) = n_pre)) (PreH7 : ((Zlength (la_den)) = m_pre)) (PreH8 : ((Zlength (lb_den)) = m_pre)) (PreH9 : (poly_nonzero_Z la_den )) (PreH10 : (poly_nonzero_Z lb_den )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH12 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH13 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + n_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (((n_pre + n_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + n_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full out_num_pre ((n_pre + n_pre ) - 1 ) )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
.

Definition poly_frac_mul_partial_solve_wit_1 := poly_frac_mul_partial_solve_wit_1_pure -> poly_frac_mul_partial_solve_wit_1_aux.

Definition poly_frac_mul_partial_solve_wit_2_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH2 : (1 <= n_pre)) (PreH3 : (1 <= m_pre)) (PreH4 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH5 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : ((Zlength (la_num)) = n_pre)) (PreH7 : ((Zlength (lb_num)) = n_pre)) (PreH8 : ((Zlength (la_den)) = m_pre)) (PreH9 : ((Zlength (lb_den)) = m_pre)) (PreH10 : (poly_nonzero_Z la_den )) (PreH11 : (poly_nonzero_Z lb_den )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH13 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH14 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full out_num_pre ((n_pre + n_pre ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= m_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full out_num_pre ((n_pre + n_pre ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_mul_partial_solve_wit_2_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full out_num_pre ((n_pre + n_pre ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_mul_partial_solve_wit_2_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full out_num_pre ((n_pre + n_pre ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_mul_partial_solve_wit_2_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH2 : (1 <= n_pre)) (PreH3 : (1 <= m_pre)) (PreH4 : (((n_pre + n_pre ) - 1 ) < INT_MAX)) (PreH5 : (((m_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : ((Zlength (la_num)) = n_pre)) (PreH7 : ((Zlength (lb_num)) = n_pre)) (PreH8 : ((Zlength (la_den)) = m_pre)) (PreH9 : ((Zlength (lb_den)) = m_pre)) (PreH10 : (poly_nonzero_Z la_den )) (PreH11 : (poly_nonzero_Z lb_den )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH13 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH14 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full out_num_pre ((n_pre + n_pre ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
|--
  “ (1 <= m_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + n_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < m_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < m_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_den_pre ((m_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full out_num_pre ((n_pre + n_pre ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
.

Definition poly_frac_mul_partial_solve_wit_2 := poly_frac_mul_partial_solve_wit_2_pure -> poly_frac_mul_partial_solve_wit_2_aux.

(*----- Function poly_frac_div -----*)

Definition poly_frac_div_return_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : (poly_nonzero_Z lb_num )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full out_den_pre ((m_pre + n_pre ) - 1 ) (poly_mul_Z (la_den) (lb_num)) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
|--
  “ (poly_frac_div_spec_R la_num la_den lb_num lb_den (poly_frac_div_num_Z (la_num) (lb_den)) (poly_frac_div_den_Z (la_den) (lb_num)) ) ”
  &&  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_frac_div_num_Z (la_num) (lb_den)) )
  **  (IntArray.full out_den_pre ((m_pre + n_pre ) - 1 ) (poly_frac_div_den_Z (la_den) (lb_num)) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : (poly_nonzero_Z lb_num )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_div_spec_R la_num la_den lb_num lb_den (poly_frac_div_num_Z (la_num) (lb_den)) (poly_frac_div_den_Z (la_den) (lb_num)) ) ” 
  &&  “ ((poly_mul_Z (la_den) (lb_num)) = (poly_frac_div_den_Z (la_den) (lb_num))) ” 
  &&  “ ((poly_mul_Z (la_num) (lb_den)) = (poly_frac_div_num_Z (la_num) (lb_den))) ”
  &&  emp
).

Definition poly_frac_div_return_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : (poly_nonzero_Z lb_num )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_div_spec_R la_num la_den lb_num lb_den (poly_frac_div_num_Z (la_num) (lb_den)) (poly_frac_div_den_Z (la_den) (lb_num)) ) ”
.

Definition poly_frac_div_return_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : (poly_nonzero_Z lb_num )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_den) (lb_num)) = (poly_frac_div_den_Z (la_den) (lb_num))) ”
.

Definition poly_frac_div_return_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (1 <= n_pre)) (PreH4 : (1 <= m_pre)) (PreH5 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH6 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH7 : ((Zlength (la_num)) = n_pre)) (PreH8 : ((Zlength (lb_num)) = n_pre)) (PreH9 : ((Zlength (la_den)) = m_pre)) (PreH10 : ((Zlength (lb_den)) = m_pre)) (PreH11 : (poly_nonzero_Z la_den )) (PreH12 : (poly_nonzero_Z lb_den )) (PreH13 : (poly_nonzero_Z lb_num )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m_pre)) /\ (0 <= j_3)) /\ (j_3 < n_pre)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m_pre)) /\ (0 <= j_4)) /\ (j_4 < n_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_num) (lb_den)) = (poly_frac_div_num_Z (la_num) (lb_den))) ”
.

Definition poly_frac_div_partial_solve_wit_1_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH5 : ((Zlength (la_num)) = n_pre)) (PreH6 : ((Zlength (lb_num)) = n_pre)) (PreH7 : ((Zlength (la_den)) = m_pre)) (PreH8 : ((Zlength (lb_den)) = m_pre)) (PreH9 : (poly_nonzero_Z la_den )) (PreH10 : (poly_nonzero_Z lb_den )) (PreH11 : (poly_nonzero_Z lb_num )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH13 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH14 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH16 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH17 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : (poly_nonzero_Z lb_num )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_div_partial_solve_wit_1_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : (poly_nonzero_Z lb_num )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_div_partial_solve_wit_1_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (1 <= n_pre)) (PreH6 : (1 <= m_pre)) (PreH7 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH8 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n_pre)) (PreH10 : ((Zlength (lb_num)) = n_pre)) (PreH11 : ((Zlength (la_den)) = m_pre)) (PreH12 : ((Zlength (lb_den)) = m_pre)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : (poly_nonzero_Z lb_num )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_div_partial_solve_wit_1_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (1 <= m_pre)) (PreH3 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH4 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH5 : ((Zlength (la_num)) = n_pre)) (PreH6 : ((Zlength (lb_num)) = n_pre)) (PreH7 : ((Zlength (la_den)) = m_pre)) (PreH8 : ((Zlength (lb_den)) = m_pre)) (PreH9 : (poly_nonzero_Z la_den )) (PreH10 : (poly_nonzero_Z lb_den )) (PreH11 : (poly_nonzero_Z lb_num )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH13 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH14 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH16 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH17 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n_pre)) /\ (0 <= j)) /\ (j < m_pre)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n_pre)) /\ (0 <= j_2)) /\ (j_2 < m_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + n_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ (poly_nonzero_Z lb_num ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.undef_full out_num_pre ((n_pre + m_pre ) - 1 ) )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
.

Definition poly_frac_div_partial_solve_wit_1 := poly_frac_div_partial_solve_wit_1_pure -> poly_frac_div_partial_solve_wit_1_aux.

Definition poly_frac_div_partial_solve_wit_2_pure := 
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (1 <= n_pre)) (PreH3 : (1 <= m_pre)) (PreH4 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH6 : ((Zlength (la_num)) = n_pre)) (PreH7 : ((Zlength (lb_num)) = n_pre)) (PreH8 : ((Zlength (la_den)) = m_pre)) (PreH9 : ((Zlength (lb_den)) = m_pre)) (PreH10 : (poly_nonzero_Z la_den )) (PreH11 : (poly_nonzero_Z lb_den )) (PreH12 : (poly_nonzero_Z lb_num )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ (1 <= m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (((m_pre + n_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_num 0) )) /\ (((Znth i la_den 0) * (Znth j lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_num 0) )) /\ (((Znth i la_den 0) * (Znth j lb_num 0) ) <= INT_MAX))) ”
).

Definition poly_frac_div_partial_solve_wit_2_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_div_partial_solve_wit_2_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (m_pre <= INT_MAX)) (PreH3 : (n_pre >= INT_MIN)) (PreH4 : (m_pre >= INT_MIN)) (PreH5 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH6 : (1 <= n_pre)) (PreH7 : (1 <= m_pre)) (PreH8 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH9 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n_pre)) (PreH11 : ((Zlength (lb_num)) = n_pre)) (PreH12 : ((Zlength (la_den)) = m_pre)) (PreH13 : ((Zlength (lb_den)) = m_pre)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "b_den" ) )) # Ptr  |-> b_den_pre)
  **  ((( &( "b_num" ) )) # Ptr  |-> b_num_pre)
  **  ((( &( "a_den" ) )) # Ptr  |-> a_den_pre)
  **  ((( &( "a_num" ) )) # Ptr  |-> a_num_pre)
  **  ((( &( "out_den" ) )) # Ptr  |-> out_den_pre)
  **  ((( &( "out_num" ) )) # Ptr  |-> out_num_pre)
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_num 0) )) /\ (((Znth i la_den 0) * (Znth j lb_num 0) ) <= INT_MAX))) ”
.

Definition poly_frac_div_partial_solve_wit_2_aux := 
forall (m_pre: Z) (n_pre: Z) (b_den_pre: Z) (b_num_pre: Z) (a_den_pre: Z) (a_num_pre: Z) (out_den_pre: Z) (out_num_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (1 <= n_pre)) (PreH3 : (1 <= m_pre)) (PreH4 : (((n_pre + m_pre ) - 1 ) < INT_MAX)) (PreH5 : (((m_pre + n_pre ) - 1 ) < INT_MAX)) (PreH6 : ((Zlength (la_num)) = n_pre)) (PreH7 : ((Zlength (lb_num)) = n_pre)) (PreH8 : ((Zlength (la_den)) = m_pre)) (PreH9 : ((Zlength (lb_den)) = m_pre)) (PreH10 : (poly_nonzero_Z la_den )) (PreH11 : (poly_nonzero_Z lb_den )) (PreH12 : (poly_nonzero_Z lb_num )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH14 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH15 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
|--
  “ (1 <= m_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (((m_pre + n_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m_pre)) /\ (0 <= j)) /\ (j < n_pre)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_num 0) )) /\ (((Znth i la_den 0) * (Znth j lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m_pre)) /\ (0 <= j_2)) /\ (j_2 < n_pre)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (1 <= m_pre) ” 
  &&  “ (((n_pre + m_pre ) - 1 ) < INT_MAX) ” 
  &&  “ (((m_pre + n_pre ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n_pre) ” 
  &&  “ ((Zlength (lb_num)) = n_pre) ” 
  &&  “ ((Zlength (la_den)) = m_pre) ” 
  &&  “ ((Zlength (lb_den)) = m_pre) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ (poly_nonzero_Z lb_num ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n_pre + m_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n_pre)) /\ (0 <= j_3)) /\ (j_3 < m_pre)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n_pre)) /\ (0 <= j_4)) /\ (j_4 < m_pre)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m_pre + n_pre ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m_pre)) /\ (0 <= j_5)) /\ (j_5 < n_pre)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m_pre)) /\ (0 <= j_6)) /\ (j_6 < n_pre)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_den_pre m_pre la_den )
  **  (IntArray.full b_num_pre n_pre lb_num )
  **  (IntArray.undef_full out_den_pre ((m_pre + n_pre ) - 1 ) )
  **  (IntArray.full a_num_pre n_pre la_num )
  **  (IntArray.full b_den_pre m_pre lb_den )
  **  (IntArray.full out_num_pre ((n_pre + m_pre ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
.

Definition poly_frac_div_partial_solve_wit_2 := poly_frac_div_partial_solve_wit_2_pure -> poly_frac_div_partial_solve_wit_2_aux.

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
Axiom proof_of_poly_frac_add_safety_wit_1 : poly_frac_add_safety_wit_1.
Axiom proof_of_poly_frac_add_safety_wit_2 : poly_frac_add_safety_wit_2.
Axiom proof_of_poly_frac_add_safety_wit_3 : poly_frac_add_safety_wit_3.
Axiom proof_of_poly_frac_add_return_wit_1 : poly_frac_add_return_wit_1.
Axiom proof_of_poly_frac_add_partial_solve_wit_1_pure : poly_frac_add_partial_solve_wit_1_pure.
Axiom proof_of_poly_frac_add_partial_solve_wit_1 : poly_frac_add_partial_solve_wit_1.
Axiom proof_of_poly_frac_add_partial_solve_wit_2_pure : poly_frac_add_partial_solve_wit_2_pure.
Axiom proof_of_poly_frac_add_partial_solve_wit_2 : poly_frac_add_partial_solve_wit_2.
Axiom proof_of_poly_frac_add_partial_solve_wit_3_pure : poly_frac_add_partial_solve_wit_3_pure.
Axiom proof_of_poly_frac_add_partial_solve_wit_3 : poly_frac_add_partial_solve_wit_3.
Axiom proof_of_poly_frac_add_partial_solve_wit_4_pure : poly_frac_add_partial_solve_wit_4_pure.
Axiom proof_of_poly_frac_add_partial_solve_wit_4 : poly_frac_add_partial_solve_wit_4.
Axiom proof_of_poly_frac_sub_safety_wit_1 : poly_frac_sub_safety_wit_1.
Axiom proof_of_poly_frac_sub_safety_wit_2 : poly_frac_sub_safety_wit_2.
Axiom proof_of_poly_frac_sub_safety_wit_3 : poly_frac_sub_safety_wit_3.
Axiom proof_of_poly_frac_sub_return_wit_1 : poly_frac_sub_return_wit_1.
Axiom proof_of_poly_frac_sub_partial_solve_wit_1_pure : poly_frac_sub_partial_solve_wit_1_pure.
Axiom proof_of_poly_frac_sub_partial_solve_wit_1 : poly_frac_sub_partial_solve_wit_1.
Axiom proof_of_poly_frac_sub_partial_solve_wit_2_pure : poly_frac_sub_partial_solve_wit_2_pure.
Axiom proof_of_poly_frac_sub_partial_solve_wit_2 : poly_frac_sub_partial_solve_wit_2.
Axiom proof_of_poly_frac_sub_partial_solve_wit_3_pure : poly_frac_sub_partial_solve_wit_3_pure.
Axiom proof_of_poly_frac_sub_partial_solve_wit_3 : poly_frac_sub_partial_solve_wit_3.
Axiom proof_of_poly_frac_sub_partial_solve_wit_4_pure : poly_frac_sub_partial_solve_wit_4_pure.
Axiom proof_of_poly_frac_sub_partial_solve_wit_4 : poly_frac_sub_partial_solve_wit_4.
Axiom proof_of_poly_frac_mul_return_wit_1 : poly_frac_mul_return_wit_1.
Axiom proof_of_poly_frac_mul_partial_solve_wit_1_pure : poly_frac_mul_partial_solve_wit_1_pure.
Axiom proof_of_poly_frac_mul_partial_solve_wit_1 : poly_frac_mul_partial_solve_wit_1.
Axiom proof_of_poly_frac_mul_partial_solve_wit_2_pure : poly_frac_mul_partial_solve_wit_2_pure.
Axiom proof_of_poly_frac_mul_partial_solve_wit_2 : poly_frac_mul_partial_solve_wit_2.
Axiom proof_of_poly_frac_div_return_wit_1 : poly_frac_div_return_wit_1.
Axiom proof_of_poly_frac_div_partial_solve_wit_1_pure : poly_frac_div_partial_solve_wit_1_pure.
Axiom proof_of_poly_frac_div_partial_solve_wit_1 : poly_frac_div_partial_solve_wit_1.
Axiom proof_of_poly_frac_div_partial_solve_wit_2_pure : poly_frac_div_partial_solve_wit_2_pure.
Axiom proof_of_poly_frac_div_partial_solve_wit_2 : poly_frac_div_partial_solve_wit_2.

End VC_Correct.
