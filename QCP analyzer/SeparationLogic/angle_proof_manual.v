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
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import angle_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import angle_proof_helper.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Logic.GeneralLogic.ProofTheory.BasicLogicEquiv.
Require Import Logic.SeparationLogic.ProofTheory.DerivedRules.
Require Import Logic.SeparationLogic.ProofTheory.SeparationLogic.
Require Import Logic.PropositionalLogic.ProofTheory.Intuitionistic.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_line_angle_impl_entail_wit_1 : line_angle_impl_entail_wit_1.
Proof.
  left.
  pre_process.
  Exists sub_tmp2 sub_tmp1.
  split_pure_spatial.
  - normalize_line_angle_arith.
    let dup1 :=
      constr:(((&((ws_pre) # "rat_line_angle_workspace" ->ₛ "sub_tmp1"))
                 # Ptr |-> ws_pre_sub_tmp1)) in
    let dup2 :=
      constr:(((&((ws_pre) # "rat_line_angle_workspace" ->ₛ "sub_tmp1"))
                 # Ptr |-> sub_tmp1)) in
    sep_lift_L (cons dup1 (cons dup2 nil)).
    try rewrite !derivable1_sepcon_assoc1.
    sep_apply_l_atomic
      (dup_store_ptr
         (&((ws_pre) # "rat_line_angle_workspace" ->ₛ "sub_tmp1"))
         ws_pre_sub_tmp1 sub_tmp1).
    Intros_p Hfalse.
    contradiction.
  - normalize_line_angle_arith.
    let dup1 :=
      constr:(((&((ws_pre) # "rat_line_angle_workspace" ->ₛ "sub_tmp1"))
                 # Ptr |-> ws_pre_sub_tmp1)) in
    let dup2 :=
      constr:(((&((ws_pre) # "rat_line_angle_workspace" ->ₛ "sub_tmp1"))
                 # Ptr |-> sub_tmp1)) in
    sep_lift_L (cons dup1 (cons dup2 nil)).
    try rewrite !derivable1_sepcon_assoc1.
    sep_apply_l_atomic
      (dup_store_ptr
         (&((ws_pre) # "rat_line_angle_workspace" ->ₛ "sub_tmp1"))
         ws_pre_sub_tmp1 sub_tmp1).
    Intros_p Hfalse.
    contradiction.
Qed.

Lemma proof_of_line_angle_impl_entail_wit_2 : line_angle_impl_entail_wit_2.
Proof.
  left.
  pre_process.
  Exists ws_sub_tmp2_2 ws_sub_tmp1_2.
  split_pure_spatial.
  - unfold poly_arith_model.rat_line_store_Z,
      poly_arith_geometry.line_det_num_Z,
      poly_arith_geometry.line_det_den_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    repeat cancel.
  - repeat match goal with
    | |- _ |-- _ && _ => apply _derivable1_andp_intros
    end;
    apply derivable1s_coq_prop_r;
      try assumption;
      try (eapply line_angle_input_wf_a2_b1_Z; exact PreH18);
      try (eapply line_angle_all_int_safe_a2_b1_Z; exact PreH21);
      try lia.
Qed.

Lemma proof_of_line_angle_impl_entail_wit_3 : line_angle_impl_entail_wit_3.
Proof.
  left.
  pre_process.
  Exists ws_sub_tmp2_2 ws_sub_tmp1_2.
  split_pure_spatial.
  - unfold poly_arith_model.rat_line_store_Z,
      poly_arith_geometry.line_det_num_Z,
      poly_arith_geometry.line_det_den_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (((2 * n) + (2 * m)) - 3)
      with ((((2 * n) - 1) + ((2 * m) - 1)) - 1) by lia.
    replace ((4 * m) - 3)
      with ((((2 * m) - 1) + ((2 * m) - 1)) - 1) by lia.
    repeat cancel.
  - destruct (line_angle_dims_ok_call_Z n m PreH18) as [_ [_ [Hdeg_num Hdeg_den]]].
    pose proof PreH20 as Hcall.
    unfold poly_arith_geometry.line_det_call_ready_Z in Hcall.
    destruct Hcall as [Hpair Hready].
    unfold poly_arith_geometry.line_det_int_safe_Z in Hready.
    destruct Hready as [_ [_ Hsub]].
    repeat match goal with
    | |- _ |-- _ && _ => apply _derivable1_andp_intros
    end;
    apply derivable1s_coq_prop_r;
      try assumption;
      try exact Hpair;
      try exact Hsub;
      try exact PreH20;
      try lia.
Qed.

Lemma proof_of_line_angle_impl_entail_wit_4 : line_angle_impl_entail_wit_4.
Proof.
  left.
  pre_process.
  Exists ws_sub_tmp2_2 ws_sub_tmp1_2.
  split_pure_spatial.
  - unfold poly_arith_model.rat_line_store_Z,
      poly_arith_geometry.line_det_num_Z,
      poly_arith_geometry.line_det_den_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (((2 * n) + (2 * m)) - 3)
      with ((((2 * n) - 1) + ((2 * m) - 1)) - 1) by lia.
    replace ((4 * m) - 3)
      with ((((2 * m) - 1) + ((2 * m) - 1)) - 1) by lia.
    lazymatch goal with
    | |- context [IntArray.full ws_sub_tmp1_2 ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full ws_sub_tmp1_2 k l)
    end.
    lazymatch goal with
    | |- context [IntArray.full ws_sub_tmp2_2 ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full ws_sub_tmp2_2 k l)
    end.
    sep_apply_l_atomic
      (rat_poly_store_Z_to_undef_same_cap
         &(ws_pre # "rat_line_angle_workspace" ->ₛ "tmp_mul1")
         tmp_mul1_num tmp_mul1_den
         (2 * n - 1) (2 * m - 1)
         (poly_arith_pure.poly_frac_mul_num_Z la1_num lb2_num)
         (poly_arith_pure.poly_frac_mul_den_Z la1_den lb2_den)).
    sep_apply_l_atomic
      (rat_poly_store_Z_to_undef_same_cap
         &(ws_pre # "rat_line_angle_workspace" ->ₛ "tmp_mul2")
         tmp_mul2_num tmp_mul2_den
         (2 * n - 1) (2 * m - 1)
         (poly_arith_pure.poly_frac_mul_num_Z la2_num lb1_num)
         (poly_arith_pure.poly_frac_mul_den_Z la2_den lb1_den)).
    repeat cancel.
  - repeat match goal with
    | |- _ |-- _ && _ => apply _derivable1_andp_intros
    end;
    apply derivable1s_coq_prop_r;
      try assumption;
      try (eapply line_angle_input_wf_a1_a2_Z; exact PreH19);
      try (eapply line_angle_all_int_safe_a1_a2_Z; exact PreH22);
      try lia.
Qed.

Lemma proof_of_line_angle_impl_entail_wit_5 : line_angle_impl_entail_wit_5.
Proof.
  left.
  pre_process.
  Exists ws_sub_tmp2_2 ws_sub_tmp1_2.
  split_pure_spatial.
  - unfold poly_arith_model.rat_line_store_Z.
    normalize_line_angle_arith.
    repeat cancel.
  - repeat match goal with
    | |- _ |-- _ && _ => apply _derivable1_andp_intros
    end;
    apply derivable1s_coq_prop_r;
      try assumption;
      try (eapply line_angle_input_wf_b1_b2_Z; exact PreH18);
      try (eapply line_angle_all_int_safe_b1_b2_Z; exact PreH20);
      try lia.
Qed.

Lemma proof_of_line_angle_impl_entail_wit_6 : line_angle_impl_entail_wit_6.
Proof.
  left.
  pre_process.
  Exists ws_sub_tmp2_2 ws_sub_tmp1_2.
  split_pure_spatial.
  - unfold poly_arith_model.rat_line_store_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (((2 * n) + (2 * m)) - 3)
      with ((((2 * n) - 1) + ((2 * m) - 1)) - 1) by lia.
    replace ((4 * m) - 3)
      with ((((2 * m) - 1) + ((2 * m) - 1)) - 1) by lia.
    repeat cancel.
  - destruct (line_angle_dims_ok_call_Z n m PreH15)
      as [Hnum_lb [Hden_lb [Hdeg_num Hdeg_den]]].
    pose proof PreH17 as Hcall.
    unfold poly_arith_geometry.line_dot_call_ready_Z in Hcall.
    destruct Hcall as [Hpair Hready].
    unfold poly_arith_geometry.line_dot_int_safe_Z in Hready.
    destruct Hready as [_ [_ Hadd]].
    repeat match goal with
    | |- _ |-- _ && _ => apply _derivable1_andp_intros
    end;
    apply derivable1s_coq_prop_r;
      try assumption;
      try exact Hnum_lb;
      try exact Hden_lb;
      try exact Hdeg_num;
      try exact Hdeg_den;
      try exact Hpair;
      try exact Hadd;
      try lia.
Qed.

Lemma proof_of_line_angle_impl_entail_wit_7 : line_angle_impl_entail_wit_7.
Proof.
  left.
  pre_process.
  Exists ws_sub_tmp2 ws_sub_tmp1.
  split_pure_spatial.
  - unfold poly_arith_geometry.line_dot_num_Z,
      poly_arith_geometry.line_dot_den_Z.
    replace (((2 * n) - 1) + ((2 * m) - 1) - 1)
      with (((2 * n) + (2 * m)) - 3) by lia.
    replace (((2 * m) - 1) + ((2 * m) - 1) - 1)
      with ((4 * m) - 3) by lia.
    lazymatch goal with
    | |- context [IntArray.full ws_sub_tmp1 ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full ws_sub_tmp1 k l)
    end.
    lazymatch goal with
    | |- context [IntArray.full ws_sub_tmp2 ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full ws_sub_tmp2 k l)
    end.
    sep_apply_l_atomic
      (rat_poly_store_Z_to_undef_same_cap
         &(ws_pre # "rat_line_angle_workspace" ->ₛ "tmp_mul1")
         tmp_mul1_num tmp_mul1_den
         (2 * n - 1) (2 * m - 1)
         (poly_arith_pure.poly_frac_mul_num_Z la1_num la2_num)
         (poly_arith_pure.poly_frac_mul_den_Z la1_den la2_den)).
    sep_apply_l_atomic
      (rat_poly_store_Z_to_undef_same_cap
         &(ws_pre # "rat_line_angle_workspace" ->ₛ "tmp_mul2")
         tmp_mul2_num tmp_mul2_den
         (2 * n - 1) (2 * m - 1)
         (poly_arith_pure.poly_frac_mul_num_Z lb1_num lb2_num)
         (poly_arith_pure.poly_frac_mul_den_Z lb1_den lb2_den)).
    unfold poly_arith_model.rat_line_store_Z.
    repeat cancel.
    sep_apply_l_atomic
      (rat_angle_store_pack_workspace_out_dot_first_Z
         ws_pre out_det_num out_det_den out_dot_num out_dot_den
         (2 * n + 2 * m - 3) (4 * m - 3)
         (2 * n + 2 * m - 3) (4 * m - 3)
         (poly_arith_geometry.line_det_num_Z la1_num la1_den lb1_num lb1_den
            la2_num la2_den lb2_num lb2_den)
         (poly_arith_geometry.line_det_den_Z la1_num la1_den lb1_num lb1_den
            la2_num la2_den lb2_num lb2_den)
         (poly_arith_pure.poly_frac_add_num_Z
            (poly_arith_pure.poly_frac_mul_num_Z la1_num la2_num)
            (poly_arith_pure.poly_frac_mul_den_Z la1_den la2_den)
            (poly_arith_pure.poly_frac_mul_num_Z lb1_num lb2_num)
            (poly_arith_pure.poly_frac_mul_den_Z lb1_den lb2_den))
         (poly_arith_pure.poly_frac_add_den_Z
            (poly_arith_pure.poly_frac_mul_den_Z la1_den la2_den)
            (poly_arith_pure.poly_frac_mul_den_Z lb1_den lb2_den))).
    repeat cancel.
    all: try solve [repeat cancel | apply derivable1s_coq_prop_r; try assumption; try lia].
  - apply derivable1s_coq_prop_r.
    eapply line_angle_result_ok_intro_Z; eassumption.
Qed.

Ltac solve_angle_call_ready :=
  apply derivable1s_coq_prop_r;
  unfold poly_frac_add_call_ready_Z,
         poly_frac_mul_call_ready_Z,
         poly_frac_sub_call_ready_Z;
  do 5 (split; [try assumption; try lia |]);
  try assumption;
  try lia.

Lemma proof_of_line_angle_impl_partial_solve_wit_1_pure_split_goal_1 :
  line_angle_impl_partial_solve_wit_1_pure_split_goal_1.
Proof.
  pre_process.
  solve_angle_call_ready.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_1_pure :
  line_angle_impl_partial_solve_wit_1_pure.
Proof.
  right.
  apply proof_of_line_angle_impl_partial_solve_wit_1_pure_split_goal_1.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_2_pure_split_goal_1 :
  line_angle_impl_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
  solve_angle_call_ready.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_2_pure :
  line_angle_impl_partial_solve_wit_2_pure.
Proof.
  right.
  apply proof_of_line_angle_impl_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_3_pure_split_goal_1 :
  line_angle_impl_partial_solve_wit_3_pure_split_goal_1.
Proof.
  pre_process.
  solve_angle_call_ready.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_3_pure :
  line_angle_impl_partial_solve_wit_3_pure.
Proof.
  right.
  apply proof_of_line_angle_impl_partial_solve_wit_3_pure_split_goal_1.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_4_pure_split_goal_1 :
  line_angle_impl_partial_solve_wit_4_pure_split_goal_1.
Proof.
  pre_process.
  solve_angle_call_ready.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_4_pure :
  line_angle_impl_partial_solve_wit_4_pure.
Proof.
  right.
  apply proof_of_line_angle_impl_partial_solve_wit_4_pure_split_goal_1.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_5_pure_split_goal_1 :
  line_angle_impl_partial_solve_wit_5_pure_split_goal_1.
Proof.
  pre_process.
  solve_angle_call_ready.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_5_pure :
  line_angle_impl_partial_solve_wit_5_pure.
Proof.
  right.
  apply proof_of_line_angle_impl_partial_solve_wit_5_pure_split_goal_1.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_6_pure_split_goal_1 :
  line_angle_impl_partial_solve_wit_6_pure_split_goal_1.
Proof.
  pre_process.
  solve_angle_call_ready.
Qed.

Lemma proof_of_line_angle_impl_partial_solve_wit_6_pure :
  line_angle_impl_partial_solve_wit_6_pure.
Proof.
  right.
  apply proof_of_line_angle_impl_partial_solve_wit_6_pure_split_goal_1.
Qed.
