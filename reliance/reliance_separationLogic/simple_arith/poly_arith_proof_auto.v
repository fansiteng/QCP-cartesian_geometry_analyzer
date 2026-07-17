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
From SimpleC.EE.QCP_demos_LLM Require Import poly_arith_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Local Open Scope sac.

Lemma proof_of_poly_add_safety_wit_1 : poly_add_safety_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_add_safety_wit_3 : poly_add_safety_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_add_partial_solve_wit_1 : poly_add_partial_solve_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_add_partial_solve_wit_2 : poly_add_partial_solve_wit_2.
Proof. Admitted. 

Lemma proof_of_poly_add_partial_solve_wit_3 : poly_add_partial_solve_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_sub_safety_wit_1 : poly_sub_safety_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_sub_safety_wit_3 : poly_sub_safety_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_sub_partial_solve_wit_1 : poly_sub_partial_solve_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_sub_partial_solve_wit_2 : poly_sub_partial_solve_wit_2.
Proof. Admitted. 

Lemma proof_of_poly_sub_partial_solve_wit_3 : poly_sub_partial_solve_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_1 : poly_mul_safety_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_2 : poly_mul_safety_wit_2.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_3 : poly_mul_safety_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_4 : poly_mul_safety_wit_4.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_5 : poly_mul_safety_wit_5.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_6 : poly_mul_safety_wit_6.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_7 : poly_mul_safety_wit_7.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_8 : poly_mul_safety_wit_8.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_9 : poly_mul_safety_wit_9.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_12 : poly_mul_safety_wit_12.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_13 : poly_mul_safety_wit_13.
Proof. Admitted. 

Lemma proof_of_poly_mul_safety_wit_14 : poly_mul_safety_wit_14.
Proof. Admitted. 

Lemma proof_of_poly_mul_partial_solve_wit_1 : poly_mul_partial_solve_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_mul_partial_solve_wit_2 : poly_mul_partial_solve_wit_2.
Proof. Admitted. 

Lemma proof_of_poly_mul_partial_solve_wit_3 : poly_mul_partial_solve_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_mul_partial_solve_wit_4 : poly_mul_partial_solve_wit_4.
Proof. Admitted. 

Lemma proof_of_poly_mul_partial_solve_wit_5 : poly_mul_partial_solve_wit_5.
Proof. Admitted. 

Lemma proof_of_poly_frac_add_safety_wit_1 : poly_frac_add_safety_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_frac_add_safety_wit_2 : poly_frac_add_safety_wit_2.
Proof. Admitted. 

Lemma proof_of_poly_frac_add_safety_wit_3 : poly_frac_add_safety_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_frac_add_partial_solve_wit_1 : poly_frac_add_partial_solve_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_frac_add_partial_solve_wit_2 : poly_frac_add_partial_solve_wit_2.
Proof. Admitted. 

Lemma proof_of_poly_frac_add_partial_solve_wit_3 : poly_frac_add_partial_solve_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_frac_add_partial_solve_wit_4 : poly_frac_add_partial_solve_wit_4.
Proof. Admitted. 

Lemma proof_of_poly_frac_sub_safety_wit_1 : poly_frac_sub_safety_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_frac_sub_safety_wit_2 : poly_frac_sub_safety_wit_2.
Proof. Admitted. 

Lemma proof_of_poly_frac_sub_safety_wit_3 : poly_frac_sub_safety_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_frac_sub_partial_solve_wit_1 : poly_frac_sub_partial_solve_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_frac_sub_partial_solve_wit_2 : poly_frac_sub_partial_solve_wit_2.
Proof. Admitted. 

Lemma proof_of_poly_frac_sub_partial_solve_wit_3 : poly_frac_sub_partial_solve_wit_3.
Proof. Admitted. 

Lemma proof_of_poly_frac_sub_partial_solve_wit_4 : poly_frac_sub_partial_solve_wit_4.
Proof. Admitted. 

Lemma proof_of_poly_frac_mul_partial_solve_wit_1 : poly_frac_mul_partial_solve_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_frac_mul_partial_solve_wit_2 : poly_frac_mul_partial_solve_wit_2.
Proof. Admitted. 

Lemma proof_of_poly_frac_div_partial_solve_wit_1 : poly_frac_div_partial_solve_wit_1.
Proof. Admitted. 

Lemma proof_of_poly_frac_div_partial_solve_wit_2 : poly_frac_div_partial_solve_wit_2.
Proof. Admitted. 

