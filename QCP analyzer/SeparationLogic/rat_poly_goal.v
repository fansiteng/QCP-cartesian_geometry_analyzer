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

(*----- Function poly_is_zero -----*)

Definition poly_is_zero_safety_wit_1 := 
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l)) = n_pre)) ,
  ((( &( "is_zero" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (IntArray.full a_pre n_pre l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_is_zero_safety_wit_2 := 
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "is_zero" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_is_zero_safety_wit_3 := 
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l)) = n_pre)) (PreH5 : (0 <= is_zero)) (PreH6 : (is_zero <= 1)) (PreH7 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH8 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  (IntArray.full a_pre n_pre l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "is_zero" ) )) # Int  |-> is_zero)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_is_zero_safety_wit_4 := 
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : ((Znth i l 0) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((Zlength (l)) = n_pre)) (PreH6 : (0 <= is_zero)) (PreH7 : (is_zero <= 1)) (PreH8 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH9 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  (IntArray.full a_pre n_pre l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "is_zero" ) )) # Int  |-> is_zero)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition poly_is_zero_safety_wit_5 := 
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : ((Znth i l 0) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((Zlength (l)) = n_pre)) (PreH6 : (0 <= is_zero)) (PreH7 : (is_zero <= 1)) (PreH8 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH9 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  (IntArray.full a_pre n_pre l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "is_zero" ) )) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition poly_is_zero_safety_wit_6 := 
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : ((Znth i l 0) = 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((Zlength (l)) = n_pre)) (PreH6 : (0 <= is_zero)) (PreH7 : (is_zero <= 1)) (PreH8 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH9 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  (IntArray.full a_pre n_pre l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "is_zero" ) )) # Int  |-> is_zero)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition poly_is_zero_entail_wit_1 := 
(
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (k_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l)) = n_pre)) ,
  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ ((1 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth k l 0) = 0))) ” 
  &&  “ ((1 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) /\ ((Znth k_2 l 0) <> 0))) ”
  &&  (IntArray.full a_pre n_pre l )
) \/
(
forall (n_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l)) = n_pre)) ,
  TT && emp 
|--
  “ ((1 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth k l 0) = 0))) ”
  &&  emp
).

Definition poly_is_zero_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : ((Zlength (l)) = n_pre)) ,
  TT && emp 
|--
  “ ((1 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth k l 0) = 0))) ”
.

Definition poly_is_zero_entail_wit_2_1 := 
(
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : ((Znth i l 0) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((Zlength (l)) = n_pre)) (PreH6 : (0 <= is_zero)) (PreH7 : (is_zero <= 1)) (PreH8 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH9 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ ((0 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l 0) = 0))) ” 
  &&  “ ((0 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) /\ ((Znth k_2 l 0) <> 0))) ”
  &&  (IntArray.full a_pre n_pre l )
) \/
(
forall (n_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : ((Znth i l 0) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((Zlength (l)) = n_pre)) (PreH6 : (0 <= is_zero)) (PreH7 : (is_zero <= 1)) (PreH8 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH9 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  TT && emp 
|--
  “ ((0 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) /\ ((Znth k_2 l 0) <> 0))) ”
  &&  emp
).

Definition poly_is_zero_entail_wit_2_1_split_goal_1 := 
forall (n_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : ((Znth i l 0) <> 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((Zlength (l)) = n_pre)) (PreH6 : (0 <= is_zero)) (PreH7 : (is_zero <= 1)) (PreH8 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH9 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  TT && emp 
|--
  “ ((0 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) /\ ((Znth k_2 l 0) <> 0))) ”
.

Definition poly_is_zero_entail_wit_2_2 := 
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : ((Znth i l 0) = 0)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= n_pre)) (PreH5 : ((Zlength (l)) = n_pre)) (PreH6 : (0 <= is_zero)) (PreH7 : (is_zero <= 1)) (PreH8 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH9 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  (IntArray.full a_pre n_pre l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (0 <= is_zero) ” 
  &&  “ (is_zero <= 1) ” 
  &&  “ ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k l 0) = 0))) ” 
  &&  “ ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) /\ ((Znth k_2 l 0) <> 0))) ”
  &&  (IntArray.full a_pre n_pre l )
.

Definition poly_is_zero_return_wit_1 := 
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l)) = n_pre)) (PreH5 : (0 <= is_zero)) (PreH6 : (is_zero <= 1)) (PreH7 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH8 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  (IntArray.full a_pre n_pre l )
|--
  (“ (0 <= is_zero) ” 
  &&  “ (is_zero <= 1) ” 
  &&  “ (is_zero = 0) ” 
  &&  “ (poly_nonzero_Z l ) ”
  &&  (IntArray.full a_pre n_pre l ))
  ||
  (“ (0 <= is_zero) ” 
  &&  “ (is_zero <= 1) ” 
  &&  “ (is_zero = 1) ” 
  &&  “ (poly_zero_Z l ) ”
  &&  (IntArray.full a_pre n_pre l ))
.

Definition poly_is_zero_partial_solve_wit_1 := 
forall (n_pre: Z) (a_pre: Z) (l: (@list Z)) (k_2: Z) (is_zero: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : ((Zlength (l)) = n_pre)) (PreH5 : (0 <= is_zero)) (PreH6 : (is_zero <= 1)) (PreH7 : ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0)))) (PreH8 : ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0)))) ,
  (IntArray.full a_pre n_pre l )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (0 <= is_zero) ” 
  &&  “ (is_zero <= 1) ” 
  &&  “ ((is_zero = 1) -> forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth k l 0) = 0))) ” 
  &&  “ ((is_zero = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) /\ ((Znth k_2 l 0) <> 0))) ”
  &&  (((a_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i a_pre i 0 n_pre l )
.

(*----- Function poly_frac_add -----*)

Definition poly_frac_add_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (((n + m ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n + m ) - 1 )) ”
.

Definition poly_frac_add_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((n + m ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + m )) ”
.

Definition poly_frac_add_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_add_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (((n + m ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n + m ) - 1 )) ”
.

Definition poly_frac_add_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ ((n + m ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + m )) ”
.

Definition poly_frac_add_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_add_safety_wit_7 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (((m + m ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((m + m ) - 1 )) ”
.

Definition poly_frac_add_safety_wit_8 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ ((m + m ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (m + m )) ”
.

Definition poly_frac_add_safety_wit_9 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_add_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (poly_frac_add_spec_R la_num la_den lb_num lb_den (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_add_den_Z (la_den) (lb_den)) ) ”
  &&  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_frac_add_den_Z (la_den) (lb_den)) )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_add_spec_R la_num la_den lb_num lb_den (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_add_den_Z (la_den) (lb_den)) ) ” 
  &&  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_add_den_Z (la_den) (lb_den))) ” 
  &&  “ ((poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) = (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den))) ”
  &&  emp
).

Definition poly_frac_add_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_add_spec_R la_num la_den lb_num lb_den (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_add_den_Z (la_den) (lb_den)) ) ”
.

Definition poly_frac_add_return_wit_1_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_add_den_Z (la_den) (lb_den))) ”
.

Definition poly_frac_add_return_wit_1_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) = (poly_frac_add_num_Z (la_num) (la_den) (lb_num) (lb_den))) ”
.

Definition poly_frac_add_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + m ) - 1 ) < INT_MAX)) (PreH7 : (((m + m ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_add_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_1_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + m ) - 1 ) < INT_MAX)) (PreH7 : (((m + m ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
.

Definition poly_frac_add_partial_solve_wit_1 := poly_frac_add_partial_solve_wit_1_pure -> poly_frac_add_partial_solve_wit_1_aux.

Definition poly_frac_add_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + m ) - 1 ) < INT_MAX)) (PreH8 : (((m + m ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH29 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH30 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH31 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH32 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_add_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH29 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH30 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH31 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH32 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_2_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH29 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH30 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH31 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH32 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + m ) - 1 ) < INT_MAX)) (PreH8 : (((m + m ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
.

Definition poly_frac_add_partial_solve_wit_2 := poly_frac_add_partial_solve_wit_2_pure -> poly_frac_add_partial_solve_wit_2_aux.

Definition poly_frac_add_partial_solve_wit_3_pure := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (0 <= ((n + m ) - 1 )) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n + m ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n + m ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n + m ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n + m ) - 1 )) ”
).

Definition poly_frac_add_partial_solve_wit_3_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
.

Definition poly_frac_add_partial_solve_wit_3_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
.

Definition poly_frac_add_partial_solve_wit_3_pure_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n + m ) - 1 )) ”
.

Definition poly_frac_add_partial_solve_wit_3_pure_split_goal_4 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n + m ) - 1 )) ”
.

Definition poly_frac_add_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (0 <= ((n + m ) - 1 )) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n + m ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n + m ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) ) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
.

Definition poly_frac_add_partial_solve_wit_3 := poly_frac_add_partial_solve_wit_3_pure -> poly_frac_add_partial_solve_wit_3_aux.

Definition poly_frac_add_partial_solve_wit_4_pure := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH2 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH3 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (1 <= n)) (PreH8 : (1 <= m)) (PreH9 : (((n + m ) - 1 ) < INT_MAX)) (PreH10 : (((m + m ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n)) (PreH12 : ((Zlength (lb_num)) = n)) (PreH13 : ((Zlength (la_den)) = m)) (PreH14 : ((Zlength (lb_den)) = m)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= m) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH10 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH11 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH12 : (out_pre <> 0)) (PreH13 : (a_pre <> 0)) (PreH14 : (b_pre <> 0)) (PreH15 : (1 <= n)) (PreH16 : (1 <= m)) (PreH17 : (((n + m ) - 1 ) < INT_MAX)) (PreH18 : (((m + m ) - 1 ) < INT_MAX)) (PreH19 : ((Zlength (la_num)) = n)) (PreH20 : ((Zlength (lb_num)) = n)) (PreH21 : ((Zlength (la_den)) = m)) (PreH22 : ((Zlength (lb_den)) = m)) (PreH23 : (poly_nonzero_Z la_den )) (PreH24 : (poly_nonzero_Z lb_den )) (PreH25 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH29 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH30 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH31 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH32 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH33 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH34 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_add_partial_solve_wit_4_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH10 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH11 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH12 : (out_pre <> 0)) (PreH13 : (a_pre <> 0)) (PreH14 : (b_pre <> 0)) (PreH15 : (1 <= n)) (PreH16 : (1 <= m)) (PreH17 : (((n + m ) - 1 ) < INT_MAX)) (PreH18 : (((m + m ) - 1 ) < INT_MAX)) (PreH19 : ((Zlength (la_num)) = n)) (PreH20 : ((Zlength (lb_num)) = n)) (PreH21 : ((Zlength (la_den)) = m)) (PreH22 : ((Zlength (lb_den)) = m)) (PreH23 : (poly_nonzero_Z la_den )) (PreH24 : (poly_nonzero_Z lb_den )) (PreH25 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH29 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH30 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH31 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH32 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH33 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH34 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_4_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH10 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH11 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH12 : (out_pre <> 0)) (PreH13 : (a_pre <> 0)) (PreH14 : (b_pre <> 0)) (PreH15 : (1 <= n)) (PreH16 : (1 <= m)) (PreH17 : (((n + m ) - 1 ) < INT_MAX)) (PreH18 : (((m + m ) - 1 ) < INT_MAX)) (PreH19 : ((Zlength (la_num)) = n)) (PreH20 : ((Zlength (lb_num)) = n)) (PreH21 : ((Zlength (la_den)) = m)) (PreH22 : ((Zlength (lb_den)) = m)) (PreH23 : (poly_nonzero_Z la_den )) (PreH24 : (poly_nonzero_Z lb_den )) (PreH25 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH29 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH30 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH31 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH32 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH33 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH34 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_add_partial_solve_wit_4_aux := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH2 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH3 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (1 <= n)) (PreH8 : (1 <= m)) (PreH9 : (((n + m ) - 1 ) < INT_MAX)) (PreH10 : (((m + m ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n)) (PreH12 : ((Zlength (lb_num)) = n)) (PreH13 : ((Zlength (la_den)) = m)) (PreH14 : ((Zlength (lb_den)) = m)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= m) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_add_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) ) ” 
  &&  “ (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) ) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) + (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_add_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
.

Definition poly_frac_add_partial_solve_wit_4 := poly_frac_add_partial_solve_wit_4_pure -> poly_frac_add_partial_solve_wit_4_aux.

(*----- Function poly_frac_sub -----*)

Definition poly_frac_sub_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (((n + m ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n + m ) - 1 )) ”
.

Definition poly_frac_sub_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((n + m ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + m )) ”
.

Definition poly_frac_sub_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_sub_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (((n + m ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n + m ) - 1 )) ”
.

Definition poly_frac_sub_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ ((n + m ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + m )) ”
.

Definition poly_frac_sub_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_sub_safety_wit_7 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (((m + m ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((m + m ) - 1 )) ”
.

Definition poly_frac_sub_safety_wit_8 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ ((m + m ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (m + m )) ”
.

Definition poly_frac_sub_safety_wit_9 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_sub_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) ) ”
  &&  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) ) ” 
  &&  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_sub_den_Z (la_den) (lb_den))) ” 
  &&  “ ((poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) = (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den))) ”
  &&  emp
).

Definition poly_frac_sub_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) ) ”
.

Definition poly_frac_sub_return_wit_1_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_sub_den_Z (la_den) (lb_den))) ”
.

Definition poly_frac_sub_return_wit_1_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH3 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH4 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH5 : (out_pre <> 0)) (PreH6 : (a_pre <> 0)) (PreH7 : (b_pre <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + m ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : ((Zlength (la_num)) = n)) (PreH13 : ((Zlength (lb_num)) = n)) (PreH14 : ((Zlength (la_den)) = m)) (PreH15 : ((Zlength (lb_den)) = m)) (PreH16 : (poly_nonzero_Z la_den )) (PreH17 : (poly_nonzero_Z lb_den )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH24 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH25 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) = (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den))) ”
.

Definition poly_frac_sub_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + m ) - 1 ) < INT_MAX)) (PreH7 : (((m + m ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_sub_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_1_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + m ) - 1 ) < INT_MAX)) (PreH7 : (((m + m ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full tmp1_pre ((n + m ) - 1 ) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
.

Definition poly_frac_sub_partial_solve_wit_1 := poly_frac_sub_partial_solve_wit_1_pure -> poly_frac_sub_partial_solve_wit_1_aux.

Definition poly_frac_sub_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + m ) - 1 ) < INT_MAX)) (PreH8 : (((m + m ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH29 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH30 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH31 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH32 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_sub_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH29 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH30 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH31 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH32 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_2_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH29 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH30 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH31 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH32 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + m ) - 1 ) < INT_MAX)) (PreH8 : (((m + m ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i lb_num 0) * (Znth j la_den 0) )) /\ (((Znth i lb_num 0) * (Znth j la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_2) (j_2)) 0) + ((Znth i_2 lb_num 0) * (Znth j_2 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.undef_full tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
.

Definition poly_frac_sub_partial_solve_wit_2 := poly_frac_sub_partial_solve_wit_2_pure -> poly_frac_sub_partial_solve_wit_2_aux.

Definition poly_frac_sub_partial_solve_wit_3_pure := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (0 <= ((n + m ) - 1 )) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n + m ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n + m ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n + m ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n + m ) - 1 )) ”
).

Definition poly_frac_sub_partial_solve_wit_3_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
.

Definition poly_frac_sub_partial_solve_wit_3_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ”
.

Definition poly_frac_sub_partial_solve_wit_3_pure_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n + m ) - 1 )) ”
.

Definition poly_frac_sub_partial_solve_wit_3_pure_split_goal_4 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH10 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH11 : (out_pre <> 0)) (PreH12 : (a_pre <> 0)) (PreH13 : (b_pre <> 0)) (PreH14 : (1 <= n)) (PreH15 : (1 <= m)) (PreH16 : (((n + m ) - 1 ) < INT_MAX)) (PreH17 : (((m + m ) - 1 ) < INT_MAX)) (PreH18 : ((Zlength (la_num)) = n)) (PreH19 : ((Zlength (lb_num)) = n)) (PreH20 : ((Zlength (la_den)) = m)) (PreH21 : ((Zlength (lb_den)) = m)) (PreH22 : (poly_nonzero_Z la_den )) (PreH23 : (poly_nonzero_Z lb_den )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH28 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH29 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH31 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH32 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH33 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n + m ) - 1 )) ”
.

Definition poly_frac_sub_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (0 <= ((n + m ) - 1 )) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = ((n + m ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = ((n + m ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ ((Zlength ((poly_mul_Z (lb_num) (la_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ ((Zlength ((poly_mul_Z (la_num) (lb_den)))) = (((Zlength (la_num)) + (Zlength (la_den)) ) - 1 )) ” 
  &&  “ (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) ) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
.

Definition poly_frac_sub_partial_solve_wit_3 := poly_frac_sub_partial_solve_wit_3_pure -> poly_frac_sub_partial_solve_wit_3_aux.

Definition poly_frac_sub_partial_solve_wit_4_pure := 
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH2 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH3 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (1 <= n)) (PreH8 : (1 <= m)) (PreH9 : (((n + m ) - 1 ) < INT_MAX)) (PreH10 : (((m + m ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n)) (PreH12 : ((Zlength (lb_num)) = n)) (PreH13 : ((Zlength (la_den)) = m)) (PreH14 : ((Zlength (lb_den)) = m)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= m) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH10 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH11 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH12 : (out_pre <> 0)) (PreH13 : (a_pre <> 0)) (PreH14 : (b_pre <> 0)) (PreH15 : (1 <= n)) (PreH16 : (1 <= m)) (PreH17 : (((n + m ) - 1 ) < INT_MAX)) (PreH18 : (((m + m ) - 1 ) < INT_MAX)) (PreH19 : ((Zlength (la_num)) = n)) (PreH20 : ((Zlength (lb_num)) = n)) (PreH21 : ((Zlength (la_den)) = m)) (PreH22 : ((Zlength (lb_den)) = m)) (PreH23 : (poly_nonzero_Z la_den )) (PreH24 : (poly_nonzero_Z lb_den )) (PreH25 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH29 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH30 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH31 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH32 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH33 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH34 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_sub_partial_solve_wit_4_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH10 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH11 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH12 : (out_pre <> 0)) (PreH13 : (a_pre <> 0)) (PreH14 : (b_pre <> 0)) (PreH15 : (1 <= n)) (PreH16 : (1 <= m)) (PreH17 : (((n + m ) - 1 ) < INT_MAX)) (PreH18 : (((m + m ) - 1 ) < INT_MAX)) (PreH19 : ((Zlength (la_num)) = n)) (PreH20 : ((Zlength (lb_num)) = n)) (PreH21 : ((Zlength (la_den)) = m)) (PreH22 : ((Zlength (lb_den)) = m)) (PreH23 : (poly_nonzero_Z la_den )) (PreH24 : (poly_nonzero_Z lb_den )) (PreH25 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH29 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH30 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH31 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH32 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH33 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH34 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_4_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH10 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH11 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH12 : (out_pre <> 0)) (PreH13 : (a_pre <> 0)) (PreH14 : (b_pre <> 0)) (PreH15 : (1 <= n)) (PreH16 : (1 <= m)) (PreH17 : (((n + m ) - 1 ) < INT_MAX)) (PreH18 : (((m + m ) - 1 ) < INT_MAX)) (PreH19 : ((Zlength (la_num)) = n)) (PreH20 : ((Zlength (lb_num)) = n)) (PreH21 : ((Zlength (la_den)) = m)) (PreH22 : ((Zlength (lb_den)) = m)) (PreH23 : (poly_nonzero_Z la_den )) (PreH24 : (poly_nonzero_Z lb_den )) (PreH25 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH29 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH30 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH31 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH32 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH33 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH34 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "tmp2" ) )) # Ptr  |-> tmp2_pre)
  **  ((( &( "tmp1" ) )) # Ptr  |-> tmp1_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_sub_partial_solve_wit_4_aux := 
forall (b_pre: Z) (a_pre: Z) (tmp2_pre: Z) (tmp1_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )) (PreH2 : (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) )) (PreH3 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH4 : (out_pre <> 0)) (PreH5 : (a_pre <> 0)) (PreH6 : (b_pre <> 0)) (PreH7 : (1 <= n)) (PreH8 : (1 <= m)) (PreH9 : (((n + m ) - 1 ) < INT_MAX)) (PreH10 : (((m + m ) - 1 ) < INT_MAX)) (PreH11 : ((Zlength (la_num)) = n)) (PreH12 : ((Zlength (lb_num)) = n)) (PreH13 : ((Zlength (la_den)) = m)) (PreH14 : ((Zlength (lb_den)) = m)) (PreH15 : (poly_nonzero_Z la_den )) (PreH16 : (poly_nonzero_Z lb_den )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH21 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX)))) (PreH22 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX)))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= m) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_sub_spec_R (poly_mul_Z (la_num) (lb_den)) (poly_mul_Z (lb_num) (la_den)) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) ) ” 
  &&  “ (poly_mul_spec_R lb_num la_den (poly_mul_Z (lb_num) (la_den)) ) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < n)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) )) /\ (((Znth i_5 lb_num 0) * (Znth j_5 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < n)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_6) (j_6)) 0) + ((Znth i_6 lb_num 0) * (Znth j_6 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_4 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_4 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < m)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_den 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < m)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_den 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
  **  (IntArray.full tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_sub_Z ((poly_mul_Z (la_num) (lb_den))) ((poly_mul_Z (lb_num) (la_den)))) )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full a_num n la_num )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
.

Definition poly_frac_sub_partial_solve_wit_4 := poly_frac_sub_partial_solve_wit_4_pure -> poly_frac_sub_partial_solve_wit_4_aux.

(*----- Function poly_frac_mul -----*)

Definition poly_frac_mul_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (((n + n ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n + n ) - 1 )) ”
.

Definition poly_frac_mul_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ ((n + n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + n )) ”
.

Definition poly_frac_mul_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_mul_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + n ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (((m + m ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((m + m ) - 1 )) ”
.

Definition poly_frac_mul_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + n ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ ((m + m ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (m + m )) ”
.

Definition poly_frac_mul_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + n ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_mul_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_mul_Z (la_den) (lb_den)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + n ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (poly_frac_mul_spec_R la_num la_den lb_num lb_den (poly_frac_mul_num_Z (la_num) (lb_num)) (poly_frac_mul_den_Z (la_den) (lb_den)) ) ”
  &&  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + n ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_frac_mul_num_Z (la_num) (lb_num)) )
  **  (IntArray.full out_den ((m + m ) - 1 ) (poly_frac_mul_den_Z (la_den) (lb_den)) )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_mul_spec_R la_num la_den lb_num lb_den (poly_frac_mul_num_Z (la_num) (lb_num)) (poly_frac_mul_den_Z (la_den) (lb_den)) ) ” 
  &&  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_mul_den_Z (la_den) (lb_den))) ” 
  &&  “ ((poly_mul_Z (la_num) (lb_num)) = (poly_frac_mul_num_Z (la_num) (lb_num))) ”
  &&  emp
).

Definition poly_frac_mul_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_mul_spec_R la_num la_den lb_num lb_den (poly_frac_mul_num_Z (la_num) (lb_num)) (poly_frac_mul_den_Z (la_den) (lb_den)) ) ”
.

Definition poly_frac_mul_return_wit_1_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_den) (lb_den)) = (poly_frac_mul_den_Z (la_den) (lb_den))) ”
.

Definition poly_frac_mul_return_wit_1_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_den (poly_mul_Z (la_den) (lb_den)) )) (PreH2 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + n ) - 1 ) < INT_MAX)) (PreH9 : (((m + m ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH17 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX)))) (PreH18 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_num) (lb_num)) = (poly_frac_mul_num_Z (la_num) (lb_num))) ”
.

Definition poly_frac_mul_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + n ) - 1 ) < INT_MAX)) (PreH7 : (((m + m ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + n ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + n ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX))) ”
).

Definition poly_frac_mul_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + n ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_mul_partial_solve_wit_1_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + n ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX))) ”
.

Definition poly_frac_mul_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + n ) - 1 ) < INT_MAX)) (PreH7 : (((m + m ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH15 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH16 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + n ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= n) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_num 0) )) /\ (((Znth i la_num 0) * (Znth j lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full out_num ((n + n ) - 1 ) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
.

Definition poly_frac_mul_partial_solve_wit_1 := poly_frac_mul_partial_solve_wit_1_pure -> poly_frac_mul_partial_solve_wit_1_aux.

Definition poly_frac_mul_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + n ) - 1 ) < INT_MAX)) (PreH8 : (((m + m ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= m) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + n ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_mul_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + n ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_mul_partial_solve_wit_2_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + n ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_mul_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) )) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + n ) - 1 ) < INT_MAX)) (PreH8 : (((m + m ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
|--
  “ (1 <= m) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_den 0) )) /\ (((Znth i la_den 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_mul_spec_R la_num lb_num (poly_mul_Z (la_num) (lb_num)) ) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_den m la_den )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_den ((m + m ) - 1 ) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_num ((n + n ) - 1 ) (poly_mul_Z (la_num) (lb_num)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
.

Definition poly_frac_mul_partial_solve_wit_2 := poly_frac_mul_partial_solve_wit_2_pure -> poly_frac_mul_partial_solve_wit_2_aux.

(*----- Function poly_frac_div -----*)

Definition poly_frac_div_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_den ((m + n ) - 1 ) (poly_mul_Z (la_den) (lb_num)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (((n + m ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n + m ) - 1 )) ”
.

Definition poly_frac_div_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_den ((m + n ) - 1 ) (poly_mul_Z (la_den) (lb_num)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ ((n + m ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + m )) ”
.

Definition poly_frac_div_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_den ((m + n ) - 1 ) (poly_mul_Z (la_den) (lb_num)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_div_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_den ((m + n ) - 1 ) (poly_mul_Z (la_den) (lb_num)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (((m + n ) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((m + n ) - 1 )) ”
.

Definition poly_frac_div_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_den ((m + n ) - 1 ) (poly_mul_Z (la_den) (lb_num)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ ((m + n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (m + n )) ”
.

Definition poly_frac_div_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_den ((m + n ) - 1 ) (poly_mul_Z (la_den) (lb_num)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition poly_frac_div_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full out_den ((m + n ) - 1 ) (poly_mul_Z (la_den) (lb_num)) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + n ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
|--
  “ (poly_frac_div_spec_R la_num la_den lb_num lb_den (poly_frac_div_num_Z (la_num) (lb_den)) (poly_frac_div_den_Z (la_den) (lb_num)) ) ”
  &&  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + n ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_frac_div_num_Z (la_num) (lb_den)) )
  **  (IntArray.full out_den ((m + n ) - 1 ) (poly_frac_div_den_Z (la_den) (lb_num)) )
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_div_spec_R la_num la_den lb_num lb_den (poly_frac_div_num_Z (la_num) (lb_den)) (poly_frac_div_den_Z (la_den) (lb_num)) ) ” 
  &&  “ ((poly_mul_Z (la_den) (lb_num)) = (poly_frac_div_den_Z (la_den) (lb_num))) ” 
  &&  “ ((poly_mul_Z (la_num) (lb_den)) = (poly_frac_div_num_Z (la_num) (lb_den))) ”
  &&  emp
).

Definition poly_frac_div_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (poly_frac_div_spec_R la_num la_den lb_num lb_den (poly_frac_div_num_Z (la_num) (lb_den)) (poly_frac_div_den_Z (la_den) (lb_num)) ) ”
.

Definition poly_frac_div_return_wit_1_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_den) (lb_num)) = (poly_frac_div_den_Z (la_den) (lb_num))) ”
.

Definition poly_frac_div_return_wit_1_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (PreH1 : (poly_mul_spec_R la_den lb_num (poly_mul_Z (la_den) (lb_num)) )) (PreH2 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH3 : (out_pre <> 0)) (PreH4 : (a_pre <> 0)) (PreH5 : (b_pre <> 0)) (PreH6 : (1 <= n)) (PreH7 : (1 <= m)) (PreH8 : (((n + m ) - 1 ) < INT_MAX)) (PreH9 : (((m + n ) - 1 ) < INT_MAX)) (PreH10 : ((Zlength (la_num)) = n)) (PreH11 : ((Zlength (lb_num)) = n)) (PreH12 : ((Zlength (la_den)) = m)) (PreH13 : ((Zlength (lb_den)) = m)) (PreH14 : (poly_nonzero_Z la_den )) (PreH15 : (poly_nonzero_Z lb_den )) (PreH16 : (poly_nonzero_Z lb_num )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH18 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH21 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < m)) /\ (0 <= j_3)) /\ (j_3 < n)) -> ((INT_MIN <= ((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) )) /\ (((Znth i_3 la_den 0) * (Znth j_3 lb_num 0) ) <= INT_MAX)))) (PreH22 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < m)) /\ (0 <= j_4)) /\ (j_4 < n)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_4) (j_4)) 0) + ((Znth i_4 la_den 0) * (Znth j_4 lb_num 0) ) ) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((poly_mul_Z (la_num) (lb_den)) = (poly_frac_div_num_Z (la_num) (lb_den))) ”
.

Definition poly_frac_div_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + m ) - 1 ) < INT_MAX)) (PreH7 : (((m + n ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : (poly_nonzero_Z lb_num )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + n ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : (poly_nonzero_Z lb_num )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition poly_frac_div_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + n ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : (poly_nonzero_Z lb_num )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_div_partial_solve_wit_1_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (out_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + n ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : (poly_nonzero_Z lb_num )) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition poly_frac_div_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (out_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + m ) - 1 ) < INT_MAX)) (PreH7 : (((m + n ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : (poly_nonzero_Z lb_num )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH19 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH20 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + n ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ (poly_nonzero_Z lb_num ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full out_num ((n + m ) - 1 ) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
.

Definition poly_frac_div_partial_solve_wit_1 := poly_frac_div_partial_solve_wit_1_pure -> poly_frac_div_partial_solve_wit_1_aux.

Definition poly_frac_div_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + m ) - 1 ) < INT_MAX)) (PreH8 : (((m + n ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : (poly_nonzero_Z lb_num )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ (1 <= m) ” 
  &&  “ (1 <= n) ” 
  &&  “ (((m + n ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_num 0) )) /\ (((Znth i la_den 0) * (Znth j lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + n ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : (poly_nonzero_Z lb_num )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH28 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH29 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_num 0) )) /\ (((Znth i la_den 0) * (Znth j lb_num 0) ) <= INT_MAX))) ”
).

Definition poly_frac_div_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + n ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : (poly_nonzero_Z lb_num )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH28 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH29 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ”
.

Definition poly_frac_div_partial_solve_wit_2_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (old_out_den_deg <= INT_MAX)) (PreH2 : (old_out_num_deg <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (old_out_den_deg >= INT_MIN)) (PreH6 : (old_out_num_deg >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH10 : (out_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + n ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : (poly_nonzero_Z lb_num )) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH25 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH26 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH27 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH28 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH29 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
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
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_num 0) )) /\ (((Znth i la_den 0) * (Znth j lb_num 0) ) <= INT_MAX))) ”
.

Definition poly_frac_div_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (out_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_out_den_deg: Z) (old_out_num_deg: Z) (out_den: Z) (out_num: Z) (PreH1 : (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) )) (PreH2 : (out_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + m ) - 1 ) < INT_MAX)) (PreH8 : (((m + n ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : (poly_nonzero_Z lb_num )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH17 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX)))) (PreH18 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX)))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX)))) (PreH20 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX)))) (PreH21 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX)))) ,
  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
|--
  “ (1 <= m) ” 
  &&  “ (1 <= n) ” 
  &&  “ (((m + n ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < m)) /\ (0 <= j)) /\ (j < n)) -> ((INT_MIN <= ((Znth i la_den 0) * (Znth j lb_num 0) )) /\ (((Znth i la_den 0) * (Znth j lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < m)) /\ (0 <= j_2)) /\ (j_2 < n)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_2) (j_2)) 0) + ((Znth i_2 la_den 0) * (Znth j_2 lb_num 0) ) ) <= INT_MAX))) ” 
  &&  “ (poly_mul_spec_R la_num lb_den (poly_mul_Z (la_num) (lb_den)) ) ” 
  &&  “ (out_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + n ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ (poly_nonzero_Z lb_num ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) )) /\ (((Znth i_3 la_num 0) * (Znth j_3 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_4) (j_4)) 0) + ((Znth i_4 la_num 0) * (Znth j_4 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((m + n ) - 1 ))) -> ((INT_MIN <= (Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0)) /\ ((Znth k_3 (poly_mul_Z (la_den) (lb_num)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < n)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_num 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < n)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_num) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_num 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.undef_full out_den ((m + n ) - 1 ) )
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full out_num ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> out_num)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_out_num_deg)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> out_den)
  **  ((&((out_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_out_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
.

Definition poly_frac_div_partial_solve_wit_2 := poly_frac_div_partial_solve_wit_2_pure -> poly_frac_div_partial_solve_wit_2_aux.

(*----- Function rat_poly_is_zero -----*)

Definition rat_poly_is_zero_return_wit_1 := 
forall (p_pre: Z) (lden: (@list Z)) (lnum: (@list Z)) (m: Z) (n: Z) (den_ptr: Z) (num_ptr: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 0)) (PreH4 : (poly_nonzero_Z lnum )) (PreH5 : (p_pre <> 0)) (PreH6 : (0 <= n)) (PreH7 : (0 <= m)) (PreH8 : (n < INT_MAX)) (PreH9 : (m < INT_MAX)) (PreH10 : ((Zlength (lnum)) = n)) (PreH11 : ((Zlength (lden)) = m)) ,
  (IntArray.full num_ptr n lnum )
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> num_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> den_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full den_ptr m lden )
|--
  (“ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (retval = 0) ” 
  &&  “ (poly_nonzero_Z lnum ) ”
  &&  ((&((p_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> num_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> den_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full num_ptr n lnum )
  **  (IntArray.full den_ptr m lden ))
  ||
  (“ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (retval = 1) ” 
  &&  “ (poly_zero_Z lnum ) ”
  &&  ((&((p_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> num_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> den_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full num_ptr n lnum )
  **  (IntArray.full den_ptr m lden ))
.

Definition rat_poly_is_zero_return_wit_2 := 
forall (p_pre: Z) (lden: (@list Z)) (lnum: (@list Z)) (m: Z) (n: Z) (den_ptr: Z) (num_ptr: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 1)) (PreH4 : (poly_zero_Z lnum )) (PreH5 : (p_pre <> 0)) (PreH6 : (0 <= n)) (PreH7 : (0 <= m)) (PreH8 : (n < INT_MAX)) (PreH9 : (m < INT_MAX)) (PreH10 : ((Zlength (lnum)) = n)) (PreH11 : ((Zlength (lden)) = m)) ,
  (IntArray.full num_ptr n lnum )
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> num_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> den_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full den_ptr m lden )
|--
  (“ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (retval = 0) ” 
  &&  “ (poly_nonzero_Z lnum ) ”
  &&  ((&((p_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> num_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> den_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full num_ptr n lnum )
  **  (IntArray.full den_ptr m lden ))
  ||
  (“ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (retval = 1) ” 
  &&  “ (poly_zero_Z lnum ) ”
  &&  ((&((p_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> num_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> den_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full num_ptr n lnum )
  **  (IntArray.full den_ptr m lden ))
.

Definition rat_poly_is_zero_partial_solve_wit_1_pure := 
forall (p_pre: Z) (lden: (@list Z)) (lnum: (@list Z)) (m: Z) (n: Z) (den_ptr: Z) (num_ptr: Z) (PreH1 : (p_pre <> 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= m)) (PreH4 : (n < INT_MAX)) (PreH5 : (m < INT_MAX)) (PreH6 : ((Zlength (lnum)) = n)) (PreH7 : ((Zlength (lden)) = m)) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> num_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> den_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full num_ptr n lnum )
  **  (IntArray.full den_ptr m lden )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (lnum)) = n) ”
.

Definition rat_poly_is_zero_partial_solve_wit_1_aux := 
forall (p_pre: Z) (lden: (@list Z)) (lnum: (@list Z)) (m: Z) (n: Z) (den_ptr: Z) (num_ptr: Z) (PreH1 : (p_pre <> 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= m)) (PreH4 : (n < INT_MAX)) (PreH5 : (m < INT_MAX)) (PreH6 : ((Zlength (lnum)) = n)) (PreH7 : ((Zlength (lden)) = m)) ,
  ((&((p_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> num_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> den_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full num_ptr n lnum )
  **  (IntArray.full den_ptr m lden )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (lnum)) = n) ” 
  &&  “ (p_pre <> 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 <= m) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (lnum)) = n) ” 
  &&  “ ((Zlength (lden)) = m) ”
  &&  (IntArray.full num_ptr n lnum )
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> num_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> den_ptr)
  **  ((&((p_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full den_ptr m lden )
.

Definition rat_poly_is_zero_partial_solve_wit_1 := rat_poly_is_zero_partial_solve_wit_1_pure -> rat_poly_is_zero_partial_solve_wit_1_aux.

(*----- Function rat_poly_equal -----*)

Definition rat_poly_equal_return_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (tmp_den: Z) (tmp_num: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 0)) (PreH4 : (poly_nonzero_Z (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )) (PreH5 : (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) )) (PreH6 : (tmp_pre <> 0)) (PreH7 : (a_pre <> 0)) (PreH8 : (b_pre <> 0)) (PreH9 : (1 <= n)) (PreH10 : (1 <= m)) (PreH11 : (((n + m ) - 1 ) < INT_MAX)) (PreH12 : (((m + m ) - 1 ) < INT_MAX)) (PreH13 : ((Zlength (la_num)) = n)) (PreH14 : ((Zlength (lb_num)) = n)) (PreH15 : ((Zlength (la_den)) = m)) (PreH16 : ((Zlength (lb_den)) = m)) (PreH17 : (poly_nonzero_Z la_den )) (PreH18 : (poly_nonzero_Z lb_den )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH26 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) )
|--
  (“ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (retval = 0) ” 
  &&  “ (poly_nonzero_Z (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) ) ”
  &&  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) ))
  ||
  (“ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (retval = 1) ” 
  &&  “ (rat_poly_eq_Z la_num la_den lb_num lb_den ) ”
  &&  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) ))
.

Definition rat_poly_equal_return_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (tmp_den: Z) (tmp_num: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : (retval = 1)) (PreH4 : (poly_zero_Z (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )) (PreH5 : (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) )) (PreH6 : (tmp_pre <> 0)) (PreH7 : (a_pre <> 0)) (PreH8 : (b_pre <> 0)) (PreH9 : (1 <= n)) (PreH10 : (1 <= m)) (PreH11 : (((n + m ) - 1 ) < INT_MAX)) (PreH12 : (((m + m ) - 1 ) < INT_MAX)) (PreH13 : ((Zlength (la_num)) = n)) (PreH14 : ((Zlength (lb_num)) = n)) (PreH15 : ((Zlength (la_den)) = m)) (PreH16 : ((Zlength (lb_den)) = m)) (PreH17 : (poly_nonzero_Z la_den )) (PreH18 : (poly_nonzero_Z lb_den )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH20 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH21 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH26 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) )
|--
  (“ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (retval = 0) ” 
  &&  “ (poly_nonzero_Z (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) ) ”
  &&  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) ))
  ||
  (“ (0 <= retval) ” 
  &&  “ (retval <= 1) ” 
  &&  “ (retval = 1) ” 
  &&  “ (rat_poly_eq_Z la_num la_den lb_num lb_den ) ”
  &&  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) ))
.

Definition rat_poly_equal_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_tmp_den_deg: Z) (old_tmp_num_deg: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (tmp_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + m ) - 1 ) < INT_MAX)) (PreH7 : (((m + m ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
|--
  “ (tmp_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_tmp_den_deg: Z) (old_tmp_num_deg: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (old_tmp_den_deg <= INT_MAX)) (PreH4 : (old_tmp_num_deg <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (old_tmp_den_deg >= INT_MIN)) (PreH8 : (old_tmp_num_deg >= INT_MIN)) (PreH9 : (tmp_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
|--
  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
).

Definition rat_poly_equal_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_tmp_den_deg: Z) (old_tmp_num_deg: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (old_tmp_den_deg <= INT_MAX)) (PreH4 : (old_tmp_num_deg <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (old_tmp_den_deg >= INT_MIN)) (PreH8 : (old_tmp_num_deg >= INT_MIN)) (PreH9 : (tmp_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
|--
  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition rat_poly_equal_partial_solve_wit_1_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_tmp_den_deg: Z) (old_tmp_num_deg: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (old_tmp_den_deg <= INT_MAX)) (PreH4 : (old_tmp_num_deg <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (old_tmp_den_deg >= INT_MIN)) (PreH8 : (old_tmp_num_deg >= INT_MIN)) (PreH9 : (tmp_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
|--
  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ”
.

Definition rat_poly_equal_partial_solve_wit_1_pure_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_tmp_den_deg: Z) (old_tmp_num_deg: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (old_tmp_den_deg <= INT_MAX)) (PreH4 : (old_tmp_num_deg <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (old_tmp_den_deg >= INT_MIN)) (PreH8 : (old_tmp_num_deg >= INT_MIN)) (PreH9 : (tmp_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
|--
  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX))) ”
.

Definition rat_poly_equal_partial_solve_wit_1_pure_split_goal_4 := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_tmp_den_deg: Z) (old_tmp_num_deg: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (old_tmp_den_deg <= INT_MAX)) (PreH4 : (old_tmp_num_deg <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (old_tmp_den_deg >= INT_MIN)) (PreH8 : (old_tmp_num_deg >= INT_MIN)) (PreH9 : (tmp_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
|--
  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX))) ”
.

Definition rat_poly_equal_partial_solve_wit_1_pure_split_goal_5 := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_tmp_den_deg: Z) (old_tmp_num_deg: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (old_tmp_den_deg <= INT_MAX)) (PreH4 : (old_tmp_num_deg <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (old_tmp_den_deg >= INT_MIN)) (PreH8 : (old_tmp_num_deg >= INT_MIN)) (PreH9 : (tmp_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
|--
  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ”
.

Definition rat_poly_equal_partial_solve_wit_1_pure_split_goal_6 := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_tmp_den_deg: Z) (old_tmp_num_deg: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (old_tmp_den_deg <= INT_MAX)) (PreH4 : (old_tmp_num_deg <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (old_tmp_den_deg >= INT_MIN)) (PreH8 : (old_tmp_num_deg >= INT_MIN)) (PreH9 : (tmp_pre <> 0)) (PreH10 : (a_pre <> 0)) (PreH11 : (b_pre <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + m ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : ((Zlength (la_num)) = n)) (PreH17 : ((Zlength (lb_num)) = n)) (PreH18 : ((Zlength (la_den)) = m)) (PreH19 : ((Zlength (lb_den)) = m)) (PreH20 : (poly_nonzero_Z la_den )) (PreH21 : (poly_nonzero_Z lb_den )) (PreH22 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) (PreH25 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH26 : forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX)))) (PreH27 : forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX)))) (PreH28 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH29 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH30 : forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX)))) (PreH31 : forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
|--
  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ”
.

Definition rat_poly_equal_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (old_tmp_den_deg: Z) (old_tmp_num_deg: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (tmp_pre <> 0)) (PreH2 : (a_pre <> 0)) (PreH3 : (b_pre <> 0)) (PreH4 : (1 <= n)) (PreH5 : (1 <= m)) (PreH6 : (((n + m ) - 1 ) < INT_MAX)) (PreH7 : (((m + m ) - 1 ) < INT_MAX)) (PreH8 : ((Zlength (la_num)) = n)) (PreH9 : ((Zlength (lb_num)) = n)) (PreH10 : ((Zlength (la_den)) = m)) (PreH11 : ((Zlength (lb_den)) = m)) (PreH12 : (poly_nonzero_Z la_den )) (PreH13 : (poly_nonzero_Z lb_den )) (PreH14 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH15 : forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX)))) (PreH16 : forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX)))) (PreH17 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH18 : forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX)))) (PreH19 : forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX)))) (PreH20 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH21 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH22 : forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX)))) (PreH23 : forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX)))) ,
  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
|--
  “ (tmp_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ (tmp_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k_5 (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_7: Z) , forall (j_7: Z) , (((((0 <= i_7) /\ (i_7 < n)) /\ (0 <= j_7)) /\ (j_7 < m)) -> ((INT_MIN <= ((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) )) /\ (((Znth i_7 la_num 0) * (Znth j_7 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_8: Z) , forall (j_8: Z) , (((((0 <= i_8) /\ (i_8 < n)) /\ (0 <= j_8)) /\ (j_8 < m)) -> ((INT_MIN <= ((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) )) /\ (((Znth (i_8 + j_8 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_8) (j_8)) 0) + ((Znth i_8 la_num 0) * (Znth j_8 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_6 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_9: Z) , forall (j_9: Z) , (((((0 <= i_9) /\ (i_9 < n)) /\ (0 <= j_9)) /\ (j_9 < m)) -> ((INT_MIN <= ((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) )) /\ (((Znth i_9 lb_num 0) * (Znth j_9 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_10: Z) , forall (j_10: Z) , (((((0 <= i_10) /\ (i_10 < n)) /\ (0 <= j_10)) /\ (j_10 < m)) -> ((INT_MIN <= ((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) )) /\ (((Znth (i_10 + j_10 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_10) (j_10)) 0) + ((Znth i_10 lb_num 0) * (Znth j_10 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_7 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_7 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_8: Z) , (((0 <= k_8) /\ (k_8 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_8 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_11: Z) , forall (j_11: Z) , (((((0 <= i_11) /\ (i_11 < m)) /\ (0 <= j_11)) /\ (j_11 < m)) -> ((INT_MIN <= ((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) )) /\ (((Znth i_11 la_den 0) * (Znth j_11 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_12: Z) , forall (j_12: Z) , (((((0 <= i_12) /\ (i_12 < m)) /\ (0 <= j_12)) /\ (j_12 < m)) -> ((INT_MIN <= ((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) )) /\ (((Znth (i_12 + j_12 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_12) (j_12)) 0) + ((Znth i_12 la_den 0) * (Znth j_12 lb_den 0) ) ) <= INT_MAX))) ”
  &&  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> old_tmp_num_deg)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> old_tmp_den_deg)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.undef_full sub_tmp1_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp2_pre ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_num ((n + m ) - 1 ) )
  **  (IntArray.undef_full tmp_den ((m + m ) - 1 ) )
.

Definition rat_poly_equal_partial_solve_wit_1 := rat_poly_equal_partial_solve_wit_1_pure -> rat_poly_equal_partial_solve_wit_1_aux.

Definition rat_poly_equal_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) )) (PreH2 : (tmp_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + m ) - 1 ) < INT_MAX)) (PreH8 : (((m + m ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
|--
  “ (0 <= ((n + m ) - 1 )) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)))) = ((n + m ) - 1 )) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((m + m ) - 1 ) <= INT_MAX)) (PreH4 : (((n + m ) - 1 ) <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (((m + m ) - 1 ) >= INT_MIN)) (PreH8 : (((n + m ) - 1 ) >= INT_MIN)) (PreH9 : (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) )) (PreH10 : (tmp_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH29 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH31 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH32 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
|--
  “ ((Zlength ((poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)))) = ((n + m ) - 1 )) ”
).

Definition rat_poly_equal_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (m <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((m + m ) - 1 ) <= INT_MAX)) (PreH4 : (((n + m ) - 1 ) <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (((m + m ) - 1 ) >= INT_MIN)) (PreH8 : (((n + m ) - 1 ) >= INT_MIN)) (PreH9 : (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) )) (PreH10 : (tmp_pre <> 0)) (PreH11 : (a_pre <> 0)) (PreH12 : (b_pre <> 0)) (PreH13 : (1 <= n)) (PreH14 : (1 <= m)) (PreH15 : (((n + m ) - 1 ) < INT_MAX)) (PreH16 : (((m + m ) - 1 ) < INT_MAX)) (PreH17 : ((Zlength (la_num)) = n)) (PreH18 : ((Zlength (lb_num)) = n)) (PreH19 : ((Zlength (la_den)) = m)) (PreH20 : ((Zlength (lb_den)) = m)) (PreH21 : (poly_nonzero_Z la_den )) (PreH22 : (poly_nonzero_Z lb_den )) (PreH23 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH24 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH25 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH26 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH27 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH28 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH29 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH30 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH31 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH32 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "sub_tmp2" ) )) # Ptr  |-> sub_tmp2_pre)
  **  ((( &( "sub_tmp1" ) )) # Ptr  |-> sub_tmp1_pre)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp_pre)
|--
  “ ((Zlength ((poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)))) = ((n + m ) - 1 )) ”
.

Definition rat_poly_equal_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (sub_tmp2_pre: Z) (sub_tmp1_pre: Z) (tmp_pre: Z) (lb_den: (@list Z)) (lb_num: (@list Z)) (la_den: (@list Z)) (la_num: (@list Z)) (m: Z) (n: Z) (b_den: Z) (b_num: Z) (a_den: Z) (a_num: Z) (tmp_den: Z) (tmp_num: Z) (PreH1 : (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) )) (PreH2 : (tmp_pre <> 0)) (PreH3 : (a_pre <> 0)) (PreH4 : (b_pre <> 0)) (PreH5 : (1 <= n)) (PreH6 : (1 <= m)) (PreH7 : (((n + m ) - 1 ) < INT_MAX)) (PreH8 : (((m + m ) - 1 ) < INT_MAX)) (PreH9 : ((Zlength (la_num)) = n)) (PreH10 : ((Zlength (lb_num)) = n)) (PreH11 : ((Zlength (la_den)) = m)) (PreH12 : ((Zlength (lb_den)) = m)) (PreH13 : (poly_nonzero_Z la_den )) (PreH14 : (poly_nonzero_Z lb_den )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX)))) (PreH16 : forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX)))) (PreH17 : forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX)))) (PreH19 : forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX)))) (PreH20 : forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX)))) (PreH21 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX)))) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX)))) (PreH23 : forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX)))) (PreH24 : forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX)))) ,
  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) )
|--
  “ (0 <= ((n + m ) - 1 )) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength ((poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)))) = ((n + m ) - 1 )) ” 
  &&  “ (poly_frac_sub_spec_R la_num la_den lb_num lb_den (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) (poly_frac_sub_den_Z (la_den) (lb_den)) ) ” 
  &&  “ (tmp_pre <> 0) ” 
  &&  “ (a_pre <> 0) ” 
  &&  “ (b_pre <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (la_num)) = n) ” 
  &&  “ ((Zlength (lb_num)) = n) ” 
  &&  “ ((Zlength (la_den)) = m) ” 
  &&  “ ((Zlength (lb_den)) = m) ” 
  &&  “ (poly_nonzero_Z la_den ) ” 
  &&  “ (poly_nonzero_Z lb_den ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k (poly_mul_Z (la_num) (lb_den)) 0)) /\ ((Znth k (poly_mul_Z (la_num) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i: Z) , forall (j: Z) , (((((0 <= i) /\ (i < n)) /\ (0 <= j)) /\ (j < m)) -> ((INT_MIN <= ((Znth i la_num 0) * (Znth j lb_den 0) )) /\ (((Znth i la_num 0) * (Znth j lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_2: Z) , forall (j_2: Z) , (((((0 <= i_2) /\ (i_2 < n)) /\ (0 <= j_2)) /\ (j_2 < m)) -> ((INT_MIN <= ((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) )) /\ (((Znth (i_2 + j_2 ) (poly_mul_cell_prefix_Z (la_num) (lb_den) (i_2) (j_2)) 0) + ((Znth i_2 la_num 0) * (Znth j_2 lb_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((n + m ) - 1 ))) -> ((INT_MIN <= (Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0)) /\ ((Znth k_2 (poly_mul_Z (lb_num) (la_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_3: Z) , forall (j_3: Z) , (((((0 <= i_3) /\ (i_3 < n)) /\ (0 <= j_3)) /\ (j_3 < m)) -> ((INT_MIN <= ((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) )) /\ (((Znth i_3 lb_num 0) * (Znth j_3 la_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_4: Z) , forall (j_4: Z) , (((((0 <= i_4) /\ (i_4 < n)) /\ (0 <= j_4)) /\ (j_4 < m)) -> ((INT_MIN <= ((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) )) /\ (((Znth (i_4 + j_4 ) (poly_mul_cell_prefix_Z (lb_num) (la_den) (i_4) (j_4)) 0) + ((Znth i_4 lb_num 0) * (Znth j_4 la_den 0) ) ) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < ((n + m ) - 1 ))) -> ((INT_MIN <= ((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) )) /\ (((Znth k_3 (poly_mul_Z (la_num) (lb_den)) 0) - (Znth k_3 (poly_mul_Z (lb_num) (la_den)) 0) ) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < ((m + m ) - 1 ))) -> ((INT_MIN <= (Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0)) /\ ((Znth k_4 (poly_mul_Z (la_den) (lb_den)) 0) <= INT_MAX))) ” 
  &&  “ forall (i_5: Z) , forall (j_5: Z) , (((((0 <= i_5) /\ (i_5 < m)) /\ (0 <= j_5)) /\ (j_5 < m)) -> ((INT_MIN <= ((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) )) /\ (((Znth i_5 la_den 0) * (Znth j_5 lb_den 0) ) <= INT_MAX))) ” 
  &&  “ forall (i_6: Z) , forall (j_6: Z) , (((((0 <= i_6) /\ (i_6 < m)) /\ (0 <= j_6)) /\ (j_6 < m)) -> ((INT_MIN <= ((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) )) /\ (((Znth (i_6 + j_6 ) (poly_mul_cell_prefix_Z (la_den) (lb_den) (i_6) (j_6)) 0) + ((Znth i_6 la_den 0) * (Znth j_6 lb_den 0) ) ) <= INT_MAX))) ”
  &&  (IntArray.full tmp_num ((n + m ) - 1 ) (poly_frac_sub_num_Z (la_num) (la_den) (lb_num) (lb_den)) )
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> tmp_num)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> ((n + m ) - 1 ))
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> tmp_den)
  **  ((&((tmp_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> ((m + m ) - 1 ))
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> a_num)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> a_den)
  **  ((&((a_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num")) # Ptr  |-> b_num)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "num_deg")) # Int  |-> n)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den")) # Ptr  |-> b_den)
  **  ((&((b_pre)  # "rat_poly" ->ₛ "den_deg")) # Int  |-> m)
  **  (IntArray.full a_num n la_num )
  **  (IntArray.full a_den m la_den )
  **  (IntArray.full b_num n lb_num )
  **  (IntArray.full b_den m lb_den )
  **  (IntArray.full sub_tmp1_pre ((n + m ) - 1 ) (poly_mul_Z (la_num) (lb_den)) )
  **  (IntArray.full sub_tmp2_pre ((n + m ) - 1 ) (poly_mul_Z (lb_num) (la_den)) )
  **  (IntArray.full tmp_den ((m + m ) - 1 ) (poly_frac_sub_den_Z (la_den) (lb_den)) )
.

Definition rat_poly_equal_partial_solve_wit_2 := rat_poly_equal_partial_solve_wit_2_pure -> rat_poly_equal_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_poly_is_zero_safety_wit_1 : poly_is_zero_safety_wit_1.
Axiom proof_of_poly_is_zero_safety_wit_2 : poly_is_zero_safety_wit_2.
Axiom proof_of_poly_is_zero_safety_wit_3 : poly_is_zero_safety_wit_3.
Axiom proof_of_poly_is_zero_safety_wit_4 : poly_is_zero_safety_wit_4.
Axiom proof_of_poly_is_zero_safety_wit_5 : poly_is_zero_safety_wit_5.
Axiom proof_of_poly_is_zero_safety_wit_6 : poly_is_zero_safety_wit_6.
Axiom proof_of_poly_is_zero_entail_wit_1 : poly_is_zero_entail_wit_1.
Axiom proof_of_poly_is_zero_entail_wit_2_1 : poly_is_zero_entail_wit_2_1.
Axiom proof_of_poly_is_zero_entail_wit_2_2 : poly_is_zero_entail_wit_2_2.
Axiom proof_of_poly_is_zero_return_wit_1 : poly_is_zero_return_wit_1.
Axiom proof_of_poly_is_zero_partial_solve_wit_1 : poly_is_zero_partial_solve_wit_1.
Axiom proof_of_poly_frac_add_safety_wit_1 : poly_frac_add_safety_wit_1.
Axiom proof_of_poly_frac_add_safety_wit_2 : poly_frac_add_safety_wit_2.
Axiom proof_of_poly_frac_add_safety_wit_3 : poly_frac_add_safety_wit_3.
Axiom proof_of_poly_frac_add_safety_wit_4 : poly_frac_add_safety_wit_4.
Axiom proof_of_poly_frac_add_safety_wit_5 : poly_frac_add_safety_wit_5.
Axiom proof_of_poly_frac_add_safety_wit_6 : poly_frac_add_safety_wit_6.
Axiom proof_of_poly_frac_add_safety_wit_7 : poly_frac_add_safety_wit_7.
Axiom proof_of_poly_frac_add_safety_wit_8 : poly_frac_add_safety_wit_8.
Axiom proof_of_poly_frac_add_safety_wit_9 : poly_frac_add_safety_wit_9.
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
Axiom proof_of_poly_frac_sub_safety_wit_4 : poly_frac_sub_safety_wit_4.
Axiom proof_of_poly_frac_sub_safety_wit_5 : poly_frac_sub_safety_wit_5.
Axiom proof_of_poly_frac_sub_safety_wit_6 : poly_frac_sub_safety_wit_6.
Axiom proof_of_poly_frac_sub_safety_wit_7 : poly_frac_sub_safety_wit_7.
Axiom proof_of_poly_frac_sub_safety_wit_8 : poly_frac_sub_safety_wit_8.
Axiom proof_of_poly_frac_sub_safety_wit_9 : poly_frac_sub_safety_wit_9.
Axiom proof_of_poly_frac_sub_return_wit_1 : poly_frac_sub_return_wit_1.
Axiom proof_of_poly_frac_sub_partial_solve_wit_1_pure : poly_frac_sub_partial_solve_wit_1_pure.
Axiom proof_of_poly_frac_sub_partial_solve_wit_1 : poly_frac_sub_partial_solve_wit_1.
Axiom proof_of_poly_frac_sub_partial_solve_wit_2_pure : poly_frac_sub_partial_solve_wit_2_pure.
Axiom proof_of_poly_frac_sub_partial_solve_wit_2 : poly_frac_sub_partial_solve_wit_2.
Axiom proof_of_poly_frac_sub_partial_solve_wit_3_pure : poly_frac_sub_partial_solve_wit_3_pure.
Axiom proof_of_poly_frac_sub_partial_solve_wit_3 : poly_frac_sub_partial_solve_wit_3.
Axiom proof_of_poly_frac_sub_partial_solve_wit_4_pure : poly_frac_sub_partial_solve_wit_4_pure.
Axiom proof_of_poly_frac_sub_partial_solve_wit_4 : poly_frac_sub_partial_solve_wit_4.
Axiom proof_of_poly_frac_mul_safety_wit_1 : poly_frac_mul_safety_wit_1.
Axiom proof_of_poly_frac_mul_safety_wit_2 : poly_frac_mul_safety_wit_2.
Axiom proof_of_poly_frac_mul_safety_wit_3 : poly_frac_mul_safety_wit_3.
Axiom proof_of_poly_frac_mul_safety_wit_4 : poly_frac_mul_safety_wit_4.
Axiom proof_of_poly_frac_mul_safety_wit_5 : poly_frac_mul_safety_wit_5.
Axiom proof_of_poly_frac_mul_safety_wit_6 : poly_frac_mul_safety_wit_6.
Axiom proof_of_poly_frac_mul_return_wit_1 : poly_frac_mul_return_wit_1.
Axiom proof_of_poly_frac_mul_partial_solve_wit_1_pure : poly_frac_mul_partial_solve_wit_1_pure.
Axiom proof_of_poly_frac_mul_partial_solve_wit_1 : poly_frac_mul_partial_solve_wit_1.
Axiom proof_of_poly_frac_mul_partial_solve_wit_2_pure : poly_frac_mul_partial_solve_wit_2_pure.
Axiom proof_of_poly_frac_mul_partial_solve_wit_2 : poly_frac_mul_partial_solve_wit_2.
Axiom proof_of_poly_frac_div_safety_wit_1 : poly_frac_div_safety_wit_1.
Axiom proof_of_poly_frac_div_safety_wit_2 : poly_frac_div_safety_wit_2.
Axiom proof_of_poly_frac_div_safety_wit_3 : poly_frac_div_safety_wit_3.
Axiom proof_of_poly_frac_div_safety_wit_4 : poly_frac_div_safety_wit_4.
Axiom proof_of_poly_frac_div_safety_wit_5 : poly_frac_div_safety_wit_5.
Axiom proof_of_poly_frac_div_safety_wit_6 : poly_frac_div_safety_wit_6.
Axiom proof_of_poly_frac_div_return_wit_1 : poly_frac_div_return_wit_1.
Axiom proof_of_poly_frac_div_partial_solve_wit_1_pure : poly_frac_div_partial_solve_wit_1_pure.
Axiom proof_of_poly_frac_div_partial_solve_wit_1 : poly_frac_div_partial_solve_wit_1.
Axiom proof_of_poly_frac_div_partial_solve_wit_2_pure : poly_frac_div_partial_solve_wit_2_pure.
Axiom proof_of_poly_frac_div_partial_solve_wit_2 : poly_frac_div_partial_solve_wit_2.
Axiom proof_of_rat_poly_is_zero_return_wit_1 : rat_poly_is_zero_return_wit_1.
Axiom proof_of_rat_poly_is_zero_return_wit_2 : rat_poly_is_zero_return_wit_2.
Axiom proof_of_rat_poly_is_zero_partial_solve_wit_1_pure : rat_poly_is_zero_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_is_zero_partial_solve_wit_1 : rat_poly_is_zero_partial_solve_wit_1.
Axiom proof_of_rat_poly_equal_return_wit_1 : rat_poly_equal_return_wit_1.
Axiom proof_of_rat_poly_equal_return_wit_2 : rat_poly_equal_return_wit_2.
Axiom proof_of_rat_poly_equal_partial_solve_wit_1_pure : rat_poly_equal_partial_solve_wit_1_pure.
Axiom proof_of_rat_poly_equal_partial_solve_wit_1 : rat_poly_equal_partial_solve_wit_1.
Axiom proof_of_rat_poly_equal_partial_solve_wit_2_pure : rat_poly_equal_partial_solve_wit_2_pure.
Axiom proof_of_rat_poly_equal_partial_solve_wit_2 : rat_poly_equal_partial_solve_wit_2.

End VC_Correct.
