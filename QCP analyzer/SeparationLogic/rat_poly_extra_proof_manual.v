Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Reals.Reals.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_extra_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_extra_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_extra_lib.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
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

Ltac rat_poly_extra_simpl_self_pad :=
  match goal with
  | H : rat_poly_mul_general_call_ready_Z ?num ?den ?num ?den ?n ?m ?n ?m |- _ =>
      let Hready := fresh "Hready" in
      pose proof H as Hready;
      unfold rat_poly_mul_general_call_ready_Z,
        rat_poly_pad_pair_call_ready_Z,
        rat_poly_pad_call_ready_Z,
        rat_poly_wf_Z in Hready;
      repeat match type of Hready with
      | _ /\ _ => destruct Hready as [? Hready]
      end;
      repeat match goal with
      | Hconj : _ /\ _ |- _ => destruct Hconj
      end
  | _ => idtac
  end;
  repeat match goal with
  | |- context[Z.max ?n ?n] =>
      replace (Z.max n n) with n by lia
  | H : context[Z.max ?n ?n] |- _ =>
      replace (Z.max n n) with n in H by lia
  end;
  repeat match goal with
  | H : Zlength ?p = ?n |- context[poly_pad_Z ?p ?n] =>
      replace (poly_pad_Z p n) with p by
        (unfold poly_pad_Z; rewrite H;
         replace (n - n) with 0 by lia;
         rewrite poly_arith_pure.zeros_0; rewrite app_nil_r; reflexivity)
  | H : Zlength ?p = ?n, H2 : context[poly_pad_Z ?p ?n] |- _ =>
      replace (poly_pad_Z p n) with p in H2 by
        (unfold poly_pad_Z; rewrite H;
         replace (n - n) with 0 by lia;
         rewrite poly_arith_pure.zeros_0; rewrite app_nil_r; reflexivity)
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
  - dump_pre_spatial.
    subst target_num_deg target_den_deg.
    unfold rat_poly_pad_pair_spec_R,
      rat_poly_general_pad_num_Z,
      rat_poly_general_pad_den_Z,
      rat_poly_general_num_deg_Z,
      rat_poly_general_den_deg_Z,
      rat_poly_max_Z.
    split.
    + reflexivity.
    + split.
      * reflexivity.
      * split.
        -- reflexivity.
        -- split.
          ++ reflexivity.
          ++ intro x; repeat split; apply poly_eval_R_poly_pad_Z.
  - subst target_num_deg target_den_deg.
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



Lemma proof_of_rat_poly_square_general_entail_wit_1 : rat_poly_square_general_entail_wit_1.
Proof.
  unfold rat_poly_square_general_entail_wit_1.
  right; intros.
  rat_poly_extra_split_pures;
    try solve [rat_poly_extra_solve_pure].
  - dump_pre_spatial.
    pose proof PreH25 as Hmul.
    unfold rat_poly_mul_general_call_ready_Z in Hmul.
    destruct Hmul as [_ Hmul].
    unfold rat_poly_general_pad_num_Z, rat_poly_general_pad_den_Z,
      rat_poly_general_num_deg_Z, rat_poly_general_den_deg_Z,
      rat_poly_max_Z in Hmul.
    replace (Z.max an an) with an in Hmul by lia.
    replace (Z.max am am) with am in Hmul by lia.
    replace (poly_pad_Z la_num an) with la_num in Hmul by
      (unfold poly_pad_Z; rewrite PreH23; replace (an - an) with 0 by lia;
       rewrite poly_arith_pure.zeros_0; rewrite app_nil_r; reflexivity).
    replace (poly_pad_Z la_den am) with la_den in Hmul by
      (unfold poly_pad_Z; rewrite PreH24; replace (am - am) with 0 by lia;
       rewrite poly_arith_pure.zeros_0; rewrite app_nil_r; reflexivity).
    exact Hmul.
  - rat_poly_extra_unfold_store.
    replace (poly_pad_Z la_num an) with la_num by
      (unfold poly_pad_Z; rewrite PreH23; replace (an - an) with 0 by lia;
       rewrite poly_arith_pure.zeros_0; rewrite app_nil_r; reflexivity).
    replace (poly_pad_Z la_den am) with la_den by
      (unfold poly_pad_Z; rewrite PreH24; replace (am - am) with 0 by lia;
       rewrite poly_arith_pure.zeros_0; rewrite app_nil_r; reflexivity).
    rat_poly_extra_unfold_store.
    assert (Haddr1 :
      eval_addr_expr (RE_addr_of (LE_arrow_field
        (RE_const (eval_addr_expr (RE_addr_of
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "lhs")))
          (FET_alias "rat_poly")) "num")) =
      eval_addr_expr (RE_addr_of
        (LE_dot_field
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "lhs")
          "num"))) by (rewrite eval_addr; rewrite <- addr_of_arrow_field; reflexivity).
    assert (Haddr2 :
      eval_addr_expr (RE_addr_of (LE_arrow_field
        (RE_const (eval_addr_expr (RE_addr_of
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "lhs")))
          (FET_alias "rat_poly")) "num_deg")) =
      eval_addr_expr (RE_addr_of
        (LE_dot_field
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "lhs")
          "num_deg"))) by (rewrite eval_addr; rewrite <- addr_of_arrow_field; reflexivity).
    assert (Haddr3 :
      eval_addr_expr (RE_addr_of (LE_arrow_field
        (RE_const (eval_addr_expr (RE_addr_of
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "lhs")))
          (FET_alias "rat_poly")) "den")) =
      eval_addr_expr (RE_addr_of
        (LE_dot_field
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "lhs")
          "den"))) by (rewrite eval_addr; rewrite <- addr_of_arrow_field; reflexivity).
    assert (Haddr4 :
      eval_addr_expr (RE_addr_of (LE_arrow_field
        (RE_const (eval_addr_expr (RE_addr_of
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "lhs")))
          (FET_alias "rat_poly")) "den_deg")) =
      eval_addr_expr (RE_addr_of
        (LE_dot_field
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "lhs")
          "den_deg"))) by (rewrite eval_addr; rewrite <- addr_of_arrow_field; reflexivity).
    assert (Haddr5 :
      eval_addr_expr (RE_addr_of (LE_arrow_field
        (RE_const (eval_addr_expr (RE_addr_of
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "rhs")))
          (FET_alias "rat_poly")) "num")) =
      eval_addr_expr (RE_addr_of
        (LE_dot_field
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "rhs")
          "num"))) by (rewrite eval_addr; rewrite <- addr_of_arrow_field; reflexivity).
    assert (Haddr6 :
      eval_addr_expr (RE_addr_of (LE_arrow_field
        (RE_const (eval_addr_expr (RE_addr_of
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "rhs")))
          (FET_alias "rat_poly")) "num_deg")) =
      eval_addr_expr (RE_addr_of
        (LE_dot_field
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "rhs")
          "num_deg"))) by (rewrite eval_addr; rewrite <- addr_of_arrow_field; reflexivity).
    assert (Haddr7 :
      eval_addr_expr (RE_addr_of (LE_arrow_field
        (RE_const (eval_addr_expr (RE_addr_of
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "rhs")))
          (FET_alias "rat_poly")) "den")) =
      eval_addr_expr (RE_addr_of
        (LE_dot_field
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "rhs")
          "den"))) by (rewrite eval_addr; rewrite <- addr_of_arrow_field; reflexivity).
    assert (Haddr8 :
      eval_addr_expr (RE_addr_of (LE_arrow_field
        (RE_const (eval_addr_expr (RE_addr_of
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "rhs")))
          (FET_alias "rat_poly")) "den_deg")) =
      eval_addr_expr (RE_addr_of
        (LE_dot_field
          (LE_arrow_field (RE_const ws_pre (FET_alias "rat_poly_binary_workspace")) "rhs")
          "den_deg"))) by (rewrite eval_addr; rewrite <- addr_of_arrow_field; reflexivity).
    rewrite Haddr1, Haddr2, Haddr3, Haddr4, Haddr5, Haddr6, Haddr7, Haddr8.
    clear Haddr1 Haddr2 Haddr3 Haddr4 Haddr5 Haddr6 Haddr7 Haddr8.
    rat_poly_extra_unfold.
    sepcon_assoc_change.
    cancel.
Qed.



Lemma proof_of_rat_poly_square_general_return_wit_1 : rat_poly_square_general_return_wit_1.
Proof.
  unfold rat_poly_square_general_return_wit_1.
  right; intros.
  apply _derivable1_andp_intros.
  - dump_pre_spatial.
    unfold rat_poly_mul_general_spec_R,
      rat_poly_mul_general_num_Z,
      rat_poly_mul_general_den_Z,
      rat_poly_general_pad_num_Z,
      rat_poly_general_pad_den_Z,
      rat_poly_general_num_deg_Z,
      rat_poly_general_den_deg_Z,
      rat_poly_max_Z.
    replace (Z.max an an) with an by lia.
    replace (Z.max am am) with am by lia.
    replace (poly_pad_Z la_num an) with la_num by
      (rat_poly_extra_simpl_self_pad; reflexivity).
    replace (poly_pad_Z la_den am) with la_den by
      (rat_poly_extra_simpl_self_pad; reflexivity).
    destruct PreH1 as [Hnum Hden].
    repeat split; try reflexivity; [exact Hnum | exact Hden].
  - pose proof PreH7 as Hready_pad.
    unfold rat_poly_mul_general_call_ready_Z,
      rat_poly_pad_pair_call_ready_Z,
      rat_poly_pad_call_ready_Z,
      rat_poly_wf_Z in Hready_pad.
    repeat match type of Hready_pad with
    | _ /\ _ => destruct Hready_pad as [? Hready_pad]
    end.
    repeat match goal with
    | Hconj : _ /\ _ |- _ => destruct Hconj
    end.
    rat_poly_extra_unfold_store.
    rat_poly_extra_unfold.
    replace (Z.max an an) with an by lia.
    replace (Z.max am am) with am by lia.
    replace (poly_pad_Z la_num an) with la_num by
      (match goal with
       | Hlen : Zlength la_num = an |- _ =>
           unfold poly_pad_Z; rewrite Hlen;
           replace (an - an) with 0 by lia;
           rewrite poly_arith_pure.zeros_0; rewrite app_nil_r; reflexivity
       end).
    replace (poly_pad_Z la_den am) with la_den by
      (match goal with
       | Hlen : Zlength la_den = am |- _ =>
           unfold poly_pad_Z; rewrite Hlen;
           replace (am - am) with 0 by lia;
           rewrite poly_arith_pure.zeros_0; rewrite app_nil_r; reflexivity
       end).
    sepcon_assoc_change.
    cancel.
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


Lemma proof_of_poly_neg_copy_safety_wit_2 : poly_neg_copy_safety_wit_2.
Proof.
  left.
  pre_process.
  specialize (PreH7 i).
  assert (0 <= i /\ i < n_pre) by lia.
  specialize (PreH7 H).
  split_pures; dump_pre_spatial; lia.
Qed.


Lemma proof_of_poly_neg_copy_entail_wit_1 : poly_neg_copy_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre n_pre).
  unfold poly_neg_Z.
  change (sublist 0 0 l) with (@nil Z).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg out_pre 0 n_pre).
    cancel (IntArray.full a_pre n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    exact PreH4.
Qed.


Lemma proof_of_poly_neg_copy_entail_wit_2 : poly_neg_copy_entail_wit_2.
Proof.
  pre_process.
  replace (poly_neg_Z (sublist 0 (i + 1) l))
    with (poly_neg_Z (sublist 0 i l) ++ - Znth i l 0 :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    unfold poly_neg_Z.
    rewrite map_app.
    simpl.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 (i + 1)
      (poly_neg_Z (sublist 0 i l) ++ - Znth i l 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) n_pre).
    cancel (IntArray.full a_pre n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    exact PreH7.
Qed.


Lemma proof_of_poly_neg_copy_return_wit_1 : poly_neg_copy_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n_pre) by lia.
  subst i.
  rewrite (sublist_self l n_pre) by exact (eq_sym PreH6).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 n_pre (poly_neg_Z l)).
  replace (out_pre + 0 * sizeof(INT)) with out_pre by lia.
  rewrite Z.sub_0_r.
  cancel (IntArray.full out_pre n_pre (poly_neg_Z l)).
  cancel (IntArray.full a_pre n_pre l).
Qed.


Lemma proof_of_poly_pad_copy_entail_wit_1 : poly_pad_copy_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre target_pre).
  change (sublist 0 0 l) with (@nil Z).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg out_pre 0 target_pre).
    cancel (IntArray.full a_pre n_pre l).
  - split_pures; dump_pre_spatial; lia.
Qed.


Lemma proof_of_poly_pad_copy_entail_wit_2 : poly_pad_copy_entail_wit_2.
Proof.
  pre_process.
  replace (sublist 0 (i + 1) l)
    with (sublist 0 i l ++ Znth i l 0 :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 (i + 1)
      (sublist 0 i l ++ Znth i l 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) target_pre).
    cancel (IntArray.full a_pre n_pre l).
  - split_pures; dump_pre_spatial; lia.
Qed.



Lemma proof_of_poly_pad_copy_entail_wit_3 : poly_pad_copy_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = n_pre) by lia.
  subst i.
  rewrite (sublist_self l n_pre) by exact (eq_sym PreH7).
  replace (n_pre - n_pre) with 0 by lia.
  rewrite (IntArray.seg_empty out_pre n_pre n_pre).
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 n_pre l).
    cancel (IntArray.undef_seg out_pre n_pre target_pre).
    cancel (IntArray.full a_pre n_pre l).
  - split_pures; dump_pre_spatial; lia.
Qed.


Lemma proof_of_poly_pad_copy_entail_wit_4 : poly_pad_copy_entail_wit_4.
Proof.
  pre_process.
  replace (zeros ((i + 1) - n_pre))
    with (zeros (i - n_pre) ++ 0 :: nil).
  2: {
    replace (((i + 1) - n_pre)) with ((i - n_pre) + 1) by lia.
    rewrite poly_arith_pure.zeros_snoc by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 n_pre l).
    cancel (IntArray.seg out_pre n_pre (i + 1)
      (zeros (i - n_pre) ++ 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) target_pre).
    cancel (IntArray.full a_pre n_pre l).
  - split_pures; dump_pre_spatial; lia.
Qed.


Lemma proof_of_poly_pad_copy_return_wit_1 : poly_pad_copy_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = target_pre) by lia.
  subst i.
  unfold poly_pad_Z.
  rewrite PreH7.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_merge_to_seg out_pre 0 n_pre target_pre
    l (zeros (target_pre - n_pre))).
  sep_apply (IntArray.seg_to_full out_pre 0 target_pre
    (l ++ zeros (target_pre - n_pre))).
  replace (out_pre + 0 * sizeof(INT)) with out_pre by lia.
  rewrite Z.sub_0_r.
  cancel (IntArray.full out_pre target_pre
    (l ++ zeros (target_pre - n_pre))).
  cancel (IntArray.full a_pre n_pre l).
  lia.
Qed.



Lemma proof_of_rat_poly_neg_return_wit_1 : rat_poly_neg_return_wit_1.
Proof.
  pre_process.
  replace (poly_pad_Z la_den m) with la_den.
  2: {
    unfold poly_pad_Z.
    rewrite PreH8.
    replace (m - m) with 0 by lia.
    rewrite poly_arith_pure.zeros_0.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    unfold rat_poly_neg_spec_R.
    assert (Hneg : forall p x0,
      poly_eval_R (poly_neg_Z p) x0 = (- poly_eval_R p x0)%R).
    {
      intros p x0.
      unfold poly_neg_Z.
      induction p as [|a p IHp]; simpl.
      - lra.
      - rewrite IHp.
        rewrite opp_IZR.
        lra.
    }
    split.
    + reflexivity.
    + split.
      * reflexivity.
      * intro x.
        split.
        -- apply Hneg.
        -- reflexivity.
Qed.


Lemma proof_of_rat_poly_pad_return_wit_1 : rat_poly_pad_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    unfold rat_poly_pad_spec_R.
    split.
    + reflexivity.
    + split.
      * reflexivity.
      * intro x.
        split; apply poly_eval_R_poly_pad_Z.
Qed.

