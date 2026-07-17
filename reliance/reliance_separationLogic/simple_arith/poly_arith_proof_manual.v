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
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_goal.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Local Open Scope sac.

Lemma proof_of_poly_add_safety_wit_2_split_goal_1 : poly_add_safety_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  destruct (PreH6 i) as [_ Hup]; [lia | exact Hup].
Qed.

Lemma proof_of_poly_add_safety_wit_2_split_goal_2 : poly_add_safety_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  destruct (PreH6 i) as [Hlo _]; [lia | exact Hlo].
Qed.

Lemma proof_of_poly_add_safety_wit_2 : poly_add_safety_wit_2.
Proof.
  left.
  pre_process.
  split; entailer!.
  - destruct (PreH6 i) as [_ Hup]; [lia | exact Hup].
  - destruct (PreH6 i) as [Hlo _]; [lia | exact Hlo].
Qed.

Lemma proof_of_poly_add_entail_wit_1_split_goal_1 : poly_add_entail_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_add_entail_wit_1 : poly_add_entail_wit_1.
Proof.
  left.
  pre_process.
  Exists (@nil Z).
  entailer!.
  rewrite IntArray.seg_empty.
  sep_apply (IntArray.undef_full_to_undef_seg c_pre n_pre).
  entailer!.
Qed.

Lemma proof_of_poly_add_entail_wit_2_split_goal_1 : poly_add_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  - destruct (Z_lt_ge_dec 0 i) as [Hi_pos | Hi_npos].
    + rewrite app_Znth1 by (rewrite PreH7; lia).
      apply PreH8.
      lia.
    + assert (Hi0 : i = 0) by lia.
      subst i.
      assert (Hlen0 : Zlength l3_2 = 0) by lia.
      rewrite app_Znth2 by (rewrite Hlen0; lia).
      rewrite Hlen0.
      rewrite Z.sub_diag.
      simpl.
      reflexivity.
  - assert (Hlen : Zlength l3_2 = i) by exact PreH7.
    rewrite app_Znth2 by (rewrite Hlen; lia).
    rewrite Hlen.
    replace (i + 1 - 1) with i by lia.
    replace (i - i) with 0 by lia.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_poly_add_entail_wit_2_split_goal_2 : poly_add_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_poly_add_entail_wit_2 : poly_add_entail_wit_2.
Proof.
  left.
  pre_process.
  Exists (l3_2 ++ (Znth i l1 0 + Znth i l2 0) :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg c_pre 0 (i + 1) (l3_2 ++ (Znth i l1 0 + Znth i l2 0) :: nil)).
    cancel (IntArray.undef_seg c_pre (i + 1) n_pre).
    cancel (IntArray.full a_pre n_pre l1).
    cancel (IntArray.full b_pre n_pre l2).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH4.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial; exact PreH6.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial. intros k_2 Hk2.
      destruct (Z_lt_ge_dec k_2 i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply PreH8.
        lia.
      * assert (Hki : k_2 = i) by lia.
        subst k_2.
        assert (Hlen : Zlength l3_2 = i) by exact PreH7.
        rewrite app_Znth2 by (rewrite Hlen; lia).
        rewrite Hlen.
        rewrite Z.sub_diag.
        simpl.
        reflexivity.
Qed.

Lemma proof_of_poly_add_return_wit_1_split_goal_1 : poly_add_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply poly_add_Z_spec_R_correct.
  lia.
Qed.

Lemma proof_of_poly_add_return_wit_1_split_goal_spatial : poly_add_return_wit_1_split_goal_spatial.
Proof.
  pre_process.
  assert (Hi : i = n_pre) by lia.
  assert (Hlen : Zlength l3 = n_pre) by lia.
  subst i.
  assert (Hl3 : l3 = poly_add_Z l1 l2).
  {
    apply (proj2 (list_eq_ext _ _ 0)).
    split.
    - rewrite poly_add_Z_Zlength by lia.
      rewrite PreH4.
      exact Hlen.
    - intros k Hk.
      rewrite PreH8 by lia.
      symmetry.
      apply poly_add_Z_Znth; lia.
  }
  sep_apply (IntArray.seg_to_full c_pre 0 (Zlength l3) l3).
  replace (c_pre + 0 * sizeof(INT)) with c_pre by lia.
  replace (Zlength l3 - 0) with n_pre by lia.
  rewrite Hl3.
  cancel.
Qed.

Lemma proof_of_poly_add_return_wit_1 : poly_add_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - assert (Hi : i = n_pre) by lia.
    assert (Hlen : Zlength l3 = n_pre) by lia.
    subst i.
    rewrite Hlen.
    rewrite (IntArray.undef_seg_empty c_pre n_pre).
    assert (Hl3 : l3 = poly_add_Z l1 l2).
    {
      apply (proj2 (list_eq_ext _ _ 0)).
      split.
      * rewrite poly_add_Z_Zlength by lia.
        rewrite PreH4.
        exact Hlen.
      * intros k Hk.
        rewrite PreH8 by lia.
        symmetry.
        apply poly_add_Z_Znth; lia.
    }
    sep_apply (IntArray.seg_to_full c_pre 0 n_pre l3).
    replace (c_pre + 0 * sizeof(INT)) with c_pre by lia.
    replace (n_pre - 0) with n_pre by lia.
    rewrite Hl3.
    cancel (IntArray.full a_pre n_pre l1).
    cancel (IntArray.full b_pre n_pre l2).
    cancel.
  - dump_pre_spatial.
    apply poly_add_Z_spec_R_correct.
    lia.
Qed.

Lemma proof_of_poly_sub_safety_wit_2_split_goal_1 : poly_sub_safety_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  destruct (PreH6 i) as [_ Hup]; [lia | exact Hup].
Qed.

Lemma proof_of_poly_sub_safety_wit_2_split_goal_2 : poly_sub_safety_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  destruct (PreH6 i) as [Hlo _]; [lia | exact Hlo].
Qed.

Lemma proof_of_poly_sub_safety_wit_2 : poly_sub_safety_wit_2.
Proof.
  left.
  pre_process.
  split; entailer!.
  - destruct (PreH6 i) as [_ Hup]; [lia | exact Hup].
  - destruct (PreH6 i) as [Hlo _]; [lia | exact Hlo].
Qed.

Lemma proof_of_poly_sub_entail_wit_1_split_goal_1 : poly_sub_entail_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_sub_entail_wit_1 : poly_sub_entail_wit_1.
Proof.
  left.
  pre_process.
  Exists (@nil Z).
  entailer!.
  rewrite IntArray.seg_empty.
  sep_apply (IntArray.undef_full_to_undef_seg c_pre n_pre).
  entailer!.
Qed.

Lemma proof_of_poly_sub_entail_wit_2_split_goal_1 : poly_sub_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  - destruct (Z_lt_ge_dec 0 i) as [Hi_pos | Hi_npos].
    + rewrite app_Znth1 by (rewrite PreH7; lia).
      apply PreH8.
      lia.
    + assert (Hi0 : i = 0) by lia.
      subst i.
      assert (Hlen0 : Zlength l3_2 = 0) by lia.
      rewrite app_Znth2 by (rewrite Hlen0; lia).
      rewrite Hlen0.
      rewrite Z.sub_diag.
      simpl.
      reflexivity.
  - assert (Hlen : Zlength l3_2 = i) by exact PreH7.
    rewrite app_Znth2 by (rewrite Hlen; lia).
    rewrite Hlen.
    replace (i + 1 - 1) with i by lia.
    replace (i - i) with 0 by lia.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_poly_sub_entail_wit_2_split_goal_2 : poly_sub_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_poly_sub_entail_wit_2 : poly_sub_entail_wit_2.
Proof.
  left.
  pre_process.
  Exists (l3_2 ++ (Znth i l1 0 - Znth i l2 0) :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg c_pre 0 (i + 1) (l3_2 ++ (Znth i l1 0 - Znth i l2 0) :: nil)).
    cancel (IntArray.undef_seg c_pre (i + 1) n_pre).
    cancel (IntArray.full a_pre n_pre l1).
    cancel (IntArray.full b_pre n_pre l2).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH4.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial; exact PreH6.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial. intros k_2 Hk2.
      destruct (Z_lt_ge_dec k_2 i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply PreH8.
        lia.
      * assert (Hki : k_2 = i) by lia.
        subst k_2.
        assert (Hlen : Zlength l3_2 = i) by exact PreH7.
        rewrite app_Znth2 by (rewrite Hlen; lia).
        rewrite Hlen.
        rewrite Z.sub_diag.
        simpl.
        reflexivity.
Qed.

Lemma proof_of_poly_sub_return_wit_1_split_goal_1 : poly_sub_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply poly_sub_Z_spec_R_correct.
  lia.
Qed.

Lemma proof_of_poly_sub_return_wit_1_split_goal_spatial : poly_sub_return_wit_1_split_goal_spatial.
Proof.
  pre_process.
  assert (Hi : i = n_pre) by lia.
  assert (Hlen : Zlength l3 = n_pre) by lia.
  subst i.
  assert (Hl3 : l3 = poly_sub_Z l1 l2).
  {
    apply (proj2 (list_eq_ext _ _ 0)).
    split.
    - rewrite poly_sub_Z_Zlength by lia.
      rewrite PreH4.
      exact Hlen.
    - intros k Hk.
      rewrite PreH8 by lia.
      symmetry.
      apply poly_sub_Z_Znth; lia.
  }
  sep_apply (IntArray.seg_to_full c_pre 0 (Zlength l3) l3).
  replace (c_pre + 0 * sizeof(INT)) with c_pre by lia.
  replace (Zlength l3 - 0) with n_pre by lia.
  rewrite Hl3.
  cancel.
Qed.

Lemma proof_of_poly_sub_return_wit_1 : poly_sub_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - assert (Hi : i = n_pre) by lia.
    assert (Hlen : Zlength l3 = n_pre) by lia.
    subst i.
    rewrite Hlen.
    rewrite (IntArray.undef_seg_empty c_pre n_pre).
    assert (Hl3 : l3 = poly_sub_Z l1 l2).
    {
      apply (proj2 (list_eq_ext _ _ 0)).
      split.
      * rewrite poly_sub_Z_Zlength by lia.
        rewrite PreH4.
        exact Hlen.
      * intros k Hk.
        rewrite PreH8 by lia.
        symmetry.
        apply poly_sub_Z_Znth; lia.
    }
    sep_apply (IntArray.seg_to_full c_pre 0 n_pre l3).
    replace (c_pre + 0 * sizeof(INT)) with c_pre by lia.
    replace (n_pre - 0) with n_pre by lia.
    rewrite Hl3.
    cancel (IntArray.full a_pre n_pre l1).
    cancel (IntArray.full b_pre n_pre l2).
    cancel.
  - dump_pre_spatial.
    apply poly_sub_Z_spec_R_correct.
    lia.
Qed.

Lemma proof_of_poly_mul_safety_wit_10_split_goal_1 : poly_mul_safety_wit_10_split_goal_1.
Proof.
  pre_process.
  entailer!.
  destruct (PreH15 i j) as [_ Hup]; [lia | exact Hup].
Qed.

Lemma proof_of_poly_mul_safety_wit_10_split_goal_2 : poly_mul_safety_wit_10_split_goal_2.
Proof.
  pre_process.
  entailer!.
  destruct (PreH15 i j) as [Hlo _]; [lia | exact Hlo].
Qed.

Lemma proof_of_poly_mul_safety_wit_10 : poly_mul_safety_wit_10.
Proof.
  left.
  pre_process.
  split; entailer!.
  - destruct (PreH15 i j) as [_ Hup]; [lia | exact Hup].
  - destruct (PreH15 i j) as [Hlo _]; [lia | exact Hlo].
Qed.

Lemma proof_of_poly_mul_safety_wit_11_split_goal_1 : poly_mul_safety_wit_11_split_goal_1.
Proof.
  pre_process.
  entailer!.
  destruct (PreH14 i j) as [_ Hup]; [lia | exact Hup].
Qed.

Lemma proof_of_poly_mul_safety_wit_11_split_goal_2 : poly_mul_safety_wit_11_split_goal_2.
Proof.
  pre_process.
  entailer!.
  destruct (PreH14 i j) as [Hlo _]; [lia | exact Hlo].
Qed.

Lemma proof_of_poly_mul_safety_wit_11 : poly_mul_safety_wit_11.
Proof.
  left.
  pre_process.
  split; entailer!.
  - destruct (PreH14 i j) as [_ Hup]; [lia | exact Hup].
  - destruct (PreH14 i j) as [Hlo _]; [lia | exact Hlo].
Qed.

Lemma proof_of_poly_mul_entail_wit_1_split_goal_1 : poly_mul_entail_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_mul_entail_wit_1 : poly_mul_entail_wit_1.
Proof.
  left.
  pre_process.
  rewrite IntArray.seg_empty.
  sep_apply (IntArray.undef_full_to_undef_seg c_pre ((n_pre + m_pre) - 1)).
  entailer!.
Qed.

Lemma proof_of_poly_mul_entail_wit_2_split_goal_1 : poly_mul_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  symmetry.
  apply zeros_snoc.
  lia.
Qed.

Lemma proof_of_poly_mul_entail_wit_2 : poly_mul_entail_wit_2.
Proof.
  left.
  pre_process.
  rewrite <- zeros_snoc by lia.
  entailer!.
Qed.

Lemma proof_of_poly_mul_entail_wit_3_split_goal_1 : poly_mul_entail_wit_3_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_mul_entail_wit_3_split_goal_spatial : poly_mul_entail_wit_3_split_goal_spatial.
Proof.
  pre_process.
  assert (Hi : i = (n_pre + m_pre) - 1) by lia.
  subst i.
  set (z := zeros ((n_pre + m_pre) - 1)).
  assert (Hzlen : Zlength z = (n_pre + m_pre) - 1).
  { unfold z. rewrite zeros_Zlength; lia. }
  rewrite <- Hzlen at 1.
  sep_apply
    (IntArray.seg_to_full c_pre 0 (Zlength z) z).
  replace (c_pre + 0 * sizeof(INT)) with c_pre by lia.
  replace (Zlength z - 0) with ((n_pre + m_pre) - 1).
  2: { rewrite Hzlen; lia. }
  unfold z.
  rewrite (poly_mul_prefix_zero l1 l2) by lia.
  rewrite poly_result_len_exact by lia.
  rewrite PreH4, PreH5.
  cancel.
Qed.

Lemma proof_of_poly_mul_entail_wit_3 : poly_mul_entail_wit_3.
Proof.
  left.
  pre_process.
  assert (Hi : i = (n_pre + m_pre) - 1) by lia.
  subst i.
  rewrite (IntArray.undef_seg_empty c_pre ((n_pre + m_pre) - 1)).
  set (z := zeros ((n_pre + m_pre) - 1)).
  assert (Hzlen : Zlength z = (n_pre + m_pre) - 1).
  { unfold z. rewrite zeros_Zlength; lia. }
  rewrite <- Hzlen at 1.
  sep_apply
    (IntArray.seg_to_full c_pre 0 (Zlength z) z).
  replace (c_pre + 0 * sizeof(INT)) with c_pre by lia.
  replace (Zlength z - 0) with ((n_pre + m_pre) - 1).
  2: { rewrite Hzlen; lia. }
  unfold z.
  rewrite (poly_mul_prefix_zero l1 l2) by lia.
  rewrite poly_result_len_exact by lia.
  rewrite PreH4, PreH5.
  entailer!.
Qed.

Lemma proof_of_poly_mul_entail_wit_4_split_goal_1 : poly_mul_entail_wit_4_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_mul_entail_wit_4_split_goal_2 : poly_mul_entail_wit_4_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_mul_entail_wit_4 : poly_mul_entail_wit_4.
Proof.
  left.
  pre_process.
  rewrite (poly_mul_cell_prefix_zero l1 l2 i) by lia.
  entailer!.
Qed.

Lemma proof_of_poly_mul_entail_wit_5_split_goal_1 : poly_mul_entail_wit_5_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  symmetry.
  apply poly_mul_cell_prefix_step; lia.
Qed.

Lemma proof_of_poly_mul_entail_wit_5 : poly_mul_entail_wit_5.
Proof.
  left.
  pre_process.
  rewrite <- (poly_mul_cell_prefix_step l1 l2 i j) by lia.
  entailer!.
Qed.

Lemma proof_of_poly_mul_entail_wit_6_split_goal_1 : poly_mul_entail_wit_6_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_poly_mul_entail_wit_6 : poly_mul_entail_wit_6.
Proof.
  left.
  pre_process.
  assert (Hj : j = m_pre) by lia.
  subst j.
  rewrite <- PreH9.
  rewrite (poly_mul_cell_prefix_complete l1 l2 i) by lia.
  entailer!.
  - intros i0_2 j0_2 Hrange.
    rewrite PreH9 in Hrange.
    apply PreH15.
    exact Hrange.
  - intros i0 j0 Hrange.
    rewrite PreH9 in Hrange.
    apply PreH14.
    exact Hrange.
  - intros k Hk.
    rewrite PreH9 in Hk.
    apply PreH13.
    exact Hk.
Qed.

Lemma proof_of_poly_mul_return_wit_1_split_goal_1 : poly_mul_return_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  apply poly_mul_Z_spec_R_correct; lia.
Qed.

Lemma proof_of_poly_mul_return_wit_1_split_goal_2 : poly_mul_return_wit_1_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  assert (Hi : i = n_pre) by lia.
  subst i.
  unfold poly_mul_Z.
  rewrite PreH4.
  reflexivity.
Qed.

Lemma proof_of_poly_mul_return_wit_1 : poly_mul_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - assert (Hi : i = n_pre) by lia.
    subst i.
    unfold poly_mul_Z.
    rewrite PreH4.
    cancel (IntArray.full a_pre n_pre l1).
    cancel (IntArray.full b_pre m_pre l2).
    cancel.
  - dump_pre_spatial.
    apply poly_mul_Z_spec_R_correct; lia.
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
    rewrite !poly_mul_prefix_Zlength by (rewrite ?PreH9, ?PreH10, ?PreH11, ?PreH12; lia).
    unfold poly_result_len.
    rewrite PreH9, PreH10, PreH11, PreH12.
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
      rewrite !poly_mul_prefix_Zlength by (rewrite ?PreH9, ?PreH10, ?PreH11, ?PreH12; lia).
      unfold poly_result_len.
      rewrite PreH9, PreH10, PreH11, PreH12.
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
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH11, ?PreH14; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH11, ?PreH14; lia).
  rewrite PreH13, PreH14.
  lia.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_3_pure_split_goal_2 : poly_frac_add_partial_solve_wit_3_pure_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH12, ?PreH13; lia).
  rewrite PreH11, PreH12.
  lia.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_3_pure_split_goal_3 : poly_frac_add_partial_solve_wit_3_pure_split_goal_3.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH12, ?PreH13; lia).
  rewrite PreH12, PreH13.
  lia.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_3_pure_split_goal_4 : poly_frac_add_partial_solve_wit_3_pure_split_goal_4.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH11, ?PreH14; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH11, ?PreH14; lia).
  rewrite PreH11, PreH14.
  lia.
Qed.

Lemma proof_of_poly_frac_add_partial_solve_wit_3_pure : poly_frac_add_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  repeat split_pures.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH11, ?PreH14; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH11, ?PreH14; lia).
    rewrite PreH13, PreH14.
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH12, ?PreH13; lia).
    rewrite PreH11, PreH12.
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH12, ?PreH13; lia).
    rewrite PreH12, PreH13.
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH11, ?PreH14; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH11, ?PreH14; lia).
    rewrite PreH11, PreH14.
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
    rewrite !poly_mul_prefix_Zlength by (rewrite ?PreH9, ?PreH10, ?PreH11, ?PreH12; lia).
    unfold poly_result_len.
    rewrite PreH9, PreH10, PreH11, PreH12.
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
      rewrite !poly_mul_prefix_Zlength by (rewrite ?PreH9, ?PreH10, ?PreH11, ?PreH12; lia).
      unfold poly_result_len.
      rewrite PreH9, PreH10, PreH11, PreH12.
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
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH11, ?PreH14; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH11, ?PreH14; lia).
  rewrite PreH13, PreH14.
  lia.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_3_pure_split_goal_2 : poly_frac_sub_partial_solve_wit_3_pure_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH12, ?PreH13; lia).
  rewrite PreH11, PreH12.
  lia.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_3_pure_split_goal_3 : poly_frac_sub_partial_solve_wit_3_pure_split_goal_3.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH12, ?PreH13; lia).
  rewrite PreH12, PreH13.
  lia.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_3_pure_split_goal_4 : poly_frac_sub_partial_solve_wit_3_pure_split_goal_4.
Proof.
  pre_process.
  entailer!.
  unfold poly_mul_Z.
  rewrite poly_mul_prefix_Zlength by (rewrite ?PreH11, ?PreH14; lia).
  rewrite poly_result_len_exact by (rewrite ?PreH11, ?PreH14; lia).
  rewrite PreH11, PreH14.
  lia.
Qed.

Lemma proof_of_poly_frac_sub_partial_solve_wit_3_pure : poly_frac_sub_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  repeat split_pures.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH11, ?PreH14; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH11, ?PreH14; lia).
    rewrite PreH13, PreH14.
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH12, ?PreH13; lia).
    rewrite PreH11, PreH12.
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH12, ?PreH13; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH12, ?PreH13; lia).
    rewrite PreH12, PreH13.
    lia.
  - entailer!.
    unfold poly_mul_Z.
    rewrite poly_mul_prefix_Zlength by (rewrite ?PreH11, ?PreH14; lia).
    rewrite poly_result_len_exact by (rewrite ?PreH11, ?PreH14; lia).
    rewrite PreH11, PreH14.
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
