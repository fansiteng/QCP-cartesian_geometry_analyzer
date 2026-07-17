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
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Local Open Scope sac.

Lemma proof_of_poly_frac_add_return_wit_1_split_goal_1 : poly_frac_add_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply poly_frac_add_spec_R_intro; assumption.
Qed.

Lemma proof_of_poly_frac_add_return_wit_1_split_goal_2 : poly_frac_add_return_wit_1_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_add_return_wit_1_split_goal_3 : poly_frac_add_return_wit_1_split_goal_3.
Proof.
  pre_process.
  entailer!.
  unfold poly_frac_add_num_Z.
  rewrite poly_add_pad_eq_poly_add_Z.
  - reflexivity.
  - unfold poly_mul_Z.
    rewrite !poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13, ?PreH14, ?PreH15; lia).
    unfold poly_result_len.
    rewrite PreH12, PreH13, PreH14, PreH15.
    lia.
Qed.

Lemma proof_of_poly_frac_add_return_wit_1 : poly_frac_add_return_wit_1.
Proof.
  aggressive_pre_process.
  split_pures.
  entailer!.
  - unfold poly_frac_add_num_Z.
    rewrite poly_add_pad_eq_poly_add_Z.
    + reflexivity.
    + unfold poly_mul_Z.
      rewrite !poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13, ?PreH14, ?PreH15; lia).
      unfold poly_result_len.
      rewrite PreH12, PreH13, PreH14, PreH15.
      lia.
  - apply poly_frac_add_spec_R_intro; assumption.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_1_pure_split_goal_1 : poly_frac_add_partial_solve_wit_1_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_1_pure_split_goal_2 : poly_frac_add_partial_solve_wit_1_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_1_pure : poly_frac_add_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_2_pure_split_goal_1 : poly_frac_add_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_2_pure_split_goal_2 : poly_frac_add_partial_solve_wit_2_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_2_pure : poly_frac_add_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_3_pure_split_goal_1 : poly_frac_add_partial_solve_wit_3_pure_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH18, ?PreH21; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH18, ?PreH21; lia).
  lia.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_3_pure_split_goal_2 : poly_frac_add_partial_solve_wit_3_pure_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH19, ?PreH20; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH19, ?PreH20; lia).
  lia.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_3_pure_split_goal_3 : poly_frac_add_partial_solve_wit_3_pure_split_goal_3.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH19, ?PreH20; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH19, ?PreH20; lia).
  rewrite ?PreH19, ?PreH20.
  lia.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_3_pure_split_goal_4 : poly_frac_add_partial_solve_wit_3_pure_split_goal_4.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH18, ?PreH21; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH18, ?PreH21; lia).
  rewrite ?PreH18, ?PreH21.
  lia.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_3_pure : poly_frac_add_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  repeat split_pures.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH18, ?PreH21; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH18, ?PreH21; lia).
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH19, ?PreH20; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH19, ?PreH20; lia).
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH19, ?PreH20; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH19, ?PreH20; lia).
    rewrite ?PreH19, ?PreH20.
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH18, ?PreH21; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH18, ?PreH21; lia).
    rewrite ?PreH18, ?PreH21.
    lia.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_4_pure_split_goal_1 : poly_frac_add_partial_solve_wit_4_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_4_pure_split_goal_2 : poly_frac_add_partial_solve_wit_4_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_4_pure : poly_frac_add_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_poly_frac_sub_return_wit_1_split_goal_1 : poly_frac_sub_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply poly_frac_sub_spec_R_intro; assumption.
Qed.

Lemma proof_of_poly_frac_sub_return_wit_1_split_goal_2 : poly_frac_sub_return_wit_1_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_sub_return_wit_1_split_goal_3 : poly_frac_sub_return_wit_1_split_goal_3.
Proof.
  pre_process.
  entailer!.
  unfold poly_frac_sub_num_Z.
  rewrite poly_sub_pad_eq_poly_sub_Z.
  - reflexivity.
  - unfold poly_mul_Z.
    rewrite !poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13, ?PreH14, ?PreH15; lia).
    unfold poly_result_len.
    rewrite PreH12, PreH13, PreH14, PreH15.
    lia.
Qed.

Lemma proof_of_poly_frac_sub_return_wit_1 : poly_frac_sub_return_wit_1.
Proof.
  aggressive_pre_process.
  split_pures.
  entailer!.
  - unfold poly_frac_sub_num_Z.
    rewrite poly_sub_pad_eq_poly_sub_Z.
    + reflexivity.
    + unfold poly_mul_Z.
      rewrite !poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13, ?PreH14, ?PreH15; lia).
      unfold poly_result_len.
      rewrite PreH12, PreH13, PreH14, PreH15.
      lia.
  - apply poly_frac_sub_spec_R_intro; assumption.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_1_pure_split_goal_1 : poly_frac_sub_partial_solve_wit_1_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_1_pure_split_goal_2 : poly_frac_sub_partial_solve_wit_1_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_1_pure : poly_frac_sub_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_2_pure_split_goal_1 : poly_frac_sub_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_2_pure_split_goal_2 : poly_frac_sub_partial_solve_wit_2_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_2_pure : poly_frac_sub_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_3_pure_split_goal_1 : poly_frac_sub_partial_solve_wit_3_pure_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH18, ?PreH21; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH18, ?PreH21; lia).
  lia.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_3_pure_split_goal_2 : poly_frac_sub_partial_solve_wit_3_pure_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH19, ?PreH20; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH19, ?PreH20; lia).
  lia.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_3_pure_split_goal_3 : poly_frac_sub_partial_solve_wit_3_pure_split_goal_3.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH19, ?PreH20; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH19, ?PreH20; lia).
  rewrite ?PreH19, ?PreH20.
  lia.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_3_pure_split_goal_4 : poly_frac_sub_partial_solve_wit_3_pure_split_goal_4.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH18, ?PreH21; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH18, ?PreH21; lia).
  rewrite ?PreH18, ?PreH21.
  lia.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_3_pure : poly_frac_sub_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  repeat split_pures.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH18, ?PreH21; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH18, ?PreH21; lia).
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH19, ?PreH20; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH19, ?PreH20; lia).
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH19, ?PreH20; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH19, ?PreH20; lia).
    rewrite ?PreH19, ?PreH20.
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH18, ?PreH21; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH18, ?PreH21; lia).
    rewrite ?PreH18, ?PreH21.
    lia.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_4_pure_split_goal_1 : poly_frac_sub_partial_solve_wit_4_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_4_pure_split_goal_2 : poly_frac_sub_partial_solve_wit_4_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_4_pure : poly_frac_sub_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_poly_frac_mul_return_wit_1_split_goal_1 : poly_frac_mul_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply poly_frac_mul_spec_R_intro; assumption.
Qed.

Lemma proof_of_poly_frac_mul_return_wit_1_split_goal_2 : poly_frac_mul_return_wit_1_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_mul_return_wit_1_split_goal_3 : poly_frac_mul_return_wit_1_split_goal_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_mul_return_wit_1 : poly_frac_mul_return_wit_1.
Proof.
  aggressive_pre_process.
  split_pures.
  entailer!.
  apply poly_frac_mul_spec_R_intro; assumption.
Qed.

Lemma proof_of_poly_frac_mul_partial_solve_wit_1_pure_split_goal_1 : poly_frac_mul_partial_solve_wit_1_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_mul_partial_solve_wit_1_pure_split_goal_2 : poly_frac_mul_partial_solve_wit_1_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_mul_partial_solve_wit_1_pure : poly_frac_mul_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_poly_frac_mul_partial_solve_wit_2_pure_split_goal_1 : poly_frac_mul_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_mul_partial_solve_wit_2_pure_split_goal_2 : poly_frac_mul_partial_solve_wit_2_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_mul_partial_solve_wit_2_pure : poly_frac_mul_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_poly_frac_div_return_wit_1_split_goal_1 : poly_frac_div_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply poly_frac_div_spec_R_intro; assumption.
Qed.

Lemma proof_of_poly_frac_div_return_wit_1_split_goal_2 : poly_frac_div_return_wit_1_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_div_return_wit_1_split_goal_3 : poly_frac_div_return_wit_1_split_goal_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_div_return_wit_1 : poly_frac_div_return_wit_1.
Proof.
  aggressive_pre_process.
  split_pures.
  entailer!.
  apply poly_frac_div_spec_R_intro; assumption.
Qed.

Lemma proof_of_poly_frac_div_partial_solve_wit_1_pure_split_goal_1 : poly_frac_div_partial_solve_wit_1_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_div_partial_solve_wit_1_pure_split_goal_2 : poly_frac_div_partial_solve_wit_1_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_div_partial_solve_wit_1_pure : poly_frac_div_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_poly_frac_div_partial_solve_wit_2_pure_split_goal_1 : poly_frac_div_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_div_partial_solve_wit_2_pure_split_goal_2 : poly_frac_div_partial_solve_wit_2_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_frac_div_partial_solve_wit_2_pure : poly_frac_div_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
Qed.
