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
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_extra_general_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_extra_general_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_extra_lib.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_model.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib.
Local Open Scope sac.

Ltac rat_poly_extra_unfold :=
  unfold rat_poly_general_pad_num_Z,
    rat_poly_general_pad_den_Z in *;
  unfold rat_poly_general_num_deg_Z,
    rat_poly_general_den_deg_Z in *;
  unfold rat_poly_max_Z in *;
  unfold rat_poly_pad_pair_call_ready_Z,
    rat_poly_pad_call_ready_Z,
    rat_poly_add_general_call_ready_Z,
    rat_poly_sub_general_call_ready_Z,
    rat_poly_mul_general_call_ready_Z,
    rat_poly_div_general_call_ready_Z in *;
  unfold rat_poly_pad_pair_spec_R,
    rat_poly_add_general_spec_R,
    rat_poly_sub_general_spec_R,
    rat_poly_mul_general_spec_R,
    rat_poly_div_general_spec_R in *;
  unfold rat_poly_add_general_num_Z,
    rat_poly_add_general_den_Z,
    rat_poly_sub_general_num_Z,
    rat_poly_sub_general_den_Z,
    rat_poly_mul_general_num_Z,
    rat_poly_mul_general_den_Z,
    rat_poly_div_general_num_Z,
    rat_poly_div_general_den_Z in *;
  unfold rat_poly_general_pad_num_Z,
    rat_poly_general_pad_den_Z in *;
  unfold rat_poly_general_num_deg_Z,
    rat_poly_general_den_deg_Z in *;
  unfold rat_poly_max_Z in *.

Ltac rat_poly_extra_solve_prop :=
  subst;
  rat_poly_extra_unfold;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end;
  intuition try lia.

Ltac rat_poly_extra_solve_pure :=
  apply derivable1s_coq_prop_r; rat_poly_extra_solve_prop.

Ltac rat_poly_extra_split_pures :=
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end.

Ltac rat_poly_extra_peel_leading_pures :=
  repeat
    (apply _derivable1_andp_intros;
     [ rat_poly_extra_solve_pure
     | idtac ]).

Ltac rat_poly_extra_unfold_store :=
  unfold poly_arith_model.rat_poly_store_Z,
    poly_arith_model.rat_poly_store_undef_Z,
    rat_poly_store_Z, rat_poly_store_undef_Z.

Ltac rat_poly_extra_solve_pad_pair_ready :=
  apply derivable1s_coq_prop_r;
  match goal with
  | H : rat_poly_add_general_call_ready_Z _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_poly_add_general_call_ready_Z in H; tauto
  | H : rat_poly_sub_general_call_ready_Z _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_poly_sub_general_call_ready_Z in H; tauto
  | H : rat_poly_mul_general_call_ready_Z _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_poly_mul_general_call_ready_Z in H; tauto
  | H : rat_poly_div_general_call_ready_Z _ _ _ _ _ _ _ _ |- _ =>
      unfold rat_poly_div_general_call_ready_Z in H; tauto
  end.

Lemma proof_of_rat_poly_general_max_int_return_wit_1 : rat_poly_general_max_int_return_wit_1.
Proof.
  hnf; left; intros.
  apply _derivable1_andp_intros.
  - rat_poly_extra_split_pures; rat_poly_extra_solve_pure.
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_rat_poly_general_max_int_return_wit_2 : rat_poly_general_max_int_return_wit_2.
Proof.
  hnf; left; intros.
  apply _derivable1_andp_intros.
  - rat_poly_extra_split_pures; rat_poly_extra_solve_pure.
  - apply derivable1_andp_elim2.
Qed.

Lemma proof_of_rat_poly_pad_pair_entail_wit_1 : rat_poly_pad_pair_entail_wit_1.
Proof.
  unfold rat_poly_pad_pair_entail_wit_1.
  right; intros.
  rat_poly_extra_unfold_store.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_poly_pad_pair_entail_wit_2 : rat_poly_pad_pair_entail_wit_2.
Proof.
  unfold rat_poly_pad_pair_entail_wit_2.
  right; intros.
  apply _derivable1_andp_intros.
  - rat_poly_extra_split_pures; rat_poly_extra_solve_pure.
  - subst.
    rat_poly_extra_unfold_store.
    rat_poly_extra_unfold.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_pad_pair_entail_wit_4 : rat_poly_pad_pair_entail_wit_4.
Proof.
  unfold rat_poly_pad_pair_entail_wit_4.
  left; intros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    subst.
    unfold rat_poly_pad_pair_spec_R.
    destruct PreH1 as [_ [_ Hpad_sem]].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [reflexivity |].
    intro x.
    specialize (Hpad_sem x).
    destruct Hpad_sem as [Hrhs_num Hrhs_den].
    split; [apply poly_eval_R_poly_pad_Z |].
    split; [apply poly_eval_R_poly_pad_Z |].
    split; [exact Hrhs_num | exact Hrhs_den].
  - subst.
    rat_poly_extra_unfold_store.
    rat_poly_extra_unfold.
    sepcon_assoc_change.
    cancel.
Qed.

Lemma proof_of_rat_poly_add_general_return_wit_1 : rat_poly_add_general_return_wit_1.
Proof.
  unfold rat_poly_add_general_return_wit_1.
  right; intros.
  rat_poly_extra_split_pures;
    try solve [rat_poly_extra_solve_pure].
  rat_poly_extra_unfold_store.
  rat_poly_extra_unfold.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_poly_add_general_partial_solve_wit_1_pure : rat_poly_add_general_partial_solve_wit_1_pure.
Proof.
  unfold rat_poly_add_general_partial_solve_wit_1_pure.
  right; intros.
  rat_poly_extra_split_pures;
    try solve [rat_poly_extra_solve_pure | rat_poly_extra_solve_pad_pair_ready].
Qed.

Lemma proof_of_rat_poly_add_general_partial_solve_wit_2_pure : rat_poly_add_general_partial_solve_wit_2_pure.
Proof.
  unfold rat_poly_add_general_partial_solve_wit_2_pure.
  right; intros.
  rat_poly_extra_solve_pad_pair_ready.
Qed.

Lemma proof_of_rat_poly_sub_general_return_wit_1 : rat_poly_sub_general_return_wit_1.
Proof.
  unfold rat_poly_sub_general_return_wit_1.
  right; intros.
  rat_poly_extra_split_pures;
    try solve [rat_poly_extra_solve_pure].
  rat_poly_extra_unfold_store.
  rat_poly_extra_unfold.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_poly_sub_general_partial_solve_wit_1_pure : rat_poly_sub_general_partial_solve_wit_1_pure.
Proof.
  unfold rat_poly_sub_general_partial_solve_wit_1_pure.
  right; intros.
  rat_poly_extra_split_pures;
    try solve [rat_poly_extra_solve_pure | rat_poly_extra_solve_pad_pair_ready].
Qed.

Lemma proof_of_rat_poly_sub_general_partial_solve_wit_2_pure : rat_poly_sub_general_partial_solve_wit_2_pure.
Proof.
  unfold rat_poly_sub_general_partial_solve_wit_2_pure.
  right; intros.
  rat_poly_extra_solve_pad_pair_ready.
Qed.

Lemma proof_of_rat_poly_mul_general_return_wit_1 : rat_poly_mul_general_return_wit_1.
Proof.
  unfold rat_poly_mul_general_return_wit_1.
  right; intros.
  rat_poly_extra_split_pures;
    try solve [rat_poly_extra_solve_pure].
  rat_poly_extra_unfold_store.
  rat_poly_extra_unfold.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_poly_mul_general_partial_solve_wit_1_pure : rat_poly_mul_general_partial_solve_wit_1_pure.
Proof.
  unfold rat_poly_mul_general_partial_solve_wit_1_pure.
  right; intros.
  rat_poly_extra_split_pures;
    try solve [rat_poly_extra_solve_pure | rat_poly_extra_solve_pad_pair_ready].
Qed.

Lemma proof_of_rat_poly_mul_general_partial_solve_wit_2_pure : rat_poly_mul_general_partial_solve_wit_2_pure.
Proof.
  unfold rat_poly_mul_general_partial_solve_wit_2_pure.
  right; intros.
  rat_poly_extra_solve_pad_pair_ready.
Qed.

Lemma proof_of_rat_poly_div_general_return_wit_1 : rat_poly_div_general_return_wit_1.
Proof.
  unfold rat_poly_div_general_return_wit_1.
  right; intros.
  rat_poly_extra_split_pures;
    try solve [rat_poly_extra_solve_pure].
  rat_poly_extra_unfold_store.
  rat_poly_extra_unfold.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma proof_of_rat_poly_div_general_partial_solve_wit_1_pure : rat_poly_div_general_partial_solve_wit_1_pure.
Proof.
  unfold rat_poly_div_general_partial_solve_wit_1_pure.
  right; intros.
  rat_poly_extra_split_pures;
    try solve [rat_poly_extra_solve_pure | rat_poly_extra_solve_pad_pair_ready].
Qed.

Lemma proof_of_rat_poly_div_general_partial_solve_wit_2_pure : rat_poly_div_general_partial_solve_wit_2_pure.
Proof.
  unfold rat_poly_div_general_partial_solve_wit_2_pure.
  right; intros.
  rat_poly_extra_solve_pad_pair_ready.
Qed.
