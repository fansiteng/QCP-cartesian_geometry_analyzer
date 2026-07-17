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

Lemma proof_of_poly_is_zero_entail_wit_1_split_goal_1 : poly_is_zero_entail_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_is_zero_entail_wit_1 : poly_is_zero_entail_wit_1.
Proof.
  right.
  pre_process.
Qed.

Lemma proof_of_poly_is_zero_entail_wit_2_1_split_goal_1 : poly_is_zero_entail_wit_2_1_split_goal_1.
Proof.
  pre_process.
  intros Hzero.
  exists i.
  repeat split; try lia.
Qed.

Lemma proof_of_poly_is_zero_entail_wit_2_1 : poly_is_zero_entail_wit_2_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - intros m Hemp Hzero.
    exact (ex_intro _ i (conj (conj PreH3 (Z.lt_succ_diag_r i)) PreH1)).
Qed.

Lemma proof_of_poly_is_zero_return_wit_1 : poly_is_zero_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n_pre) by lia.
  assert (Hzero : is_zero = 0 \/ is_zero = 1) by lia.
  destruct Hzero as [His_zero | His_one].
  - left.
    subst is_zero.
    repeat split.
    + exact PreH5.
    + exact PreH6.
    + unfold poly_nonzero_Z.
      destruct (PreH8 eq_refl) as [k [Hk Hnz]].
      exists k.
      rewrite PreH4.
      rewrite <- Hi.
      exact (conj Hk Hnz).
    + exact H.
  - right.
    subst is_zero.
    repeat split.
    + exact PreH5.
    + exact PreH6.
    + unfold poly_zero_Z.
      intros k Hk.
      rewrite PreH4 in Hk.
      rewrite <- Hi in Hk.
      apply (PreH7 eq_refl).
      exact Hk.
    + exact H.
Qed.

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

Lemma proof_of_rat_poly_equal_return_wit_2 : rat_poly_equal_return_wit_2.
Proof.
  right.
  pre_process.
  unfold rat_poly_eq_Z.
  repeat split; try assumption.
  match goal with
  | Hsp : ?P m0 |- ?Q m0 =>
      let Hent := fresh "Hent" in
      assert (Hent : P |-- Q) by (sepcon_assoc_change; cancel);
      exact (Hent m0 Hsp)
  end.
Qed.

Lemma proof_of_rat_poly_equal_partial_solve_wit_1_pure_split_goal_1 : rat_poly_equal_partial_solve_wit_1_pure_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_rat_poly_equal_partial_solve_wit_1_pure_split_goal_2 : rat_poly_equal_partial_solve_wit_1_pure_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_rat_poly_equal_partial_solve_wit_1_pure_split_goal_3 : rat_poly_equal_partial_solve_wit_1_pure_split_goal_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_rat_poly_equal_partial_solve_wit_1_pure_split_goal_4 : rat_poly_equal_partial_solve_wit_1_pure_split_goal_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_rat_poly_equal_partial_solve_wit_1_pure_split_goal_5 : rat_poly_equal_partial_solve_wit_1_pure_split_goal_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_rat_poly_equal_partial_solve_wit_1_pure_split_goal_6 : rat_poly_equal_partial_solve_wit_1_pure_split_goal_6.
Proof.
  pre_process.
Qed.

Lemma proof_of_rat_poly_equal_partial_solve_wit_1_pure : rat_poly_equal_partial_solve_wit_1_pure.
Proof.
  right.
  aggressive_pre_process.
Qed.

Lemma proof_of_rat_poly_equal_partial_solve_wit_2_pure_split_goal_1 : rat_poly_equal_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
  entailer!.
  rewrite poly_frac_sub_num_Zlength by (rewrite ?PreH17, ?PreH18, ?PreH19, ?PreH20; lia).
  lia.
Qed.

Lemma proof_of_rat_poly_equal_partial_solve_wit_2_pure : rat_poly_equal_partial_solve_wit_2_pure.
Proof.
  right.
  aggressive_pre_process.
  split_pures.
  dump_pre_spatial.
  rewrite poly_frac_sub_num_Zlength by (rewrite ?PreH17, ?PreH18, ?PreH19, ?PreH20; lia).
  lia.
Qed.

