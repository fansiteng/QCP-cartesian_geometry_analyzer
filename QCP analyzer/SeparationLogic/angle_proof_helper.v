Require Import Coq.ZArith.ZArith.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import angle_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Logic.SeparationLogic.ProofTheory.DerivedRules.
Require Import Logic.SeparationLogic.ProofTheory.SeparationLogic.
Require Import Logic.PropositionalLogic.ProofTheory.Intuitionistic.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_model.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Ltac normalize_line_angle_arith :=
  lazymatch goal with
  | n : Z, m : Z |- _ =>
      repeat match goal with
      | |- context [n + n - 1] =>
          replace (n + n - 1) with ((2 * n) - 1) by lia
      | |- context [m + m - 1] =>
          replace (m + m - 1) with ((2 * m) - 1) by lia
      | |- context [((2 * n - 1) + (2 * m - 1)) - 1] =>
          replace (((2 * n - 1) + (2 * m - 1)) - 1) with (2 * n + 2 * m - 3) by lia
      | |- context [((2 * m - 1) + (2 * m - 1)) - 1] =>
          replace (((2 * m - 1) + (2 * m - 1)) - 1) with (4 * m - 3) by lia
      end
  | _ => idtac
  end.

Ltac solve_line_angle_dup_sub_tmp1 ws0 v10 v20 :=
  let ws := constr:(ws0) in
  let v1 := constr:(v10) in
  let v2 := constr:(v20) in
  normalize_line_angle_arith;
  let dup1 :=
    constr:(((&((ws) # "rat_line_angle_workspace" ->ₛ "sub_tmp1"))
               # Ptr |-> v1)) in
  let dup2 :=
    constr:(((&((ws) # "rat_line_angle_workspace" ->ₛ "sub_tmp1"))
               # Ptr |-> v2)) in
  sep_lift_L (cons dup1 (cons dup2 nil));
  try rewrite !derivable1_sepcon_assoc1;
  sep_apply_l_atomic
    (dup_store_ptr
       (&((ws) # "rat_line_angle_workspace" ->ₛ "sub_tmp1"))
       v1 v2);
  Intros_p Hfalse;
  contradiction.

Ltac solve_line_angle_dup_sub_tmp2 ws0 v10 v20 :=
  let ws := constr:(ws0) in
  let v1 := constr:(v10) in
  let v2 := constr:(v20) in
  normalize_line_angle_arith;
  let dup1 :=
    constr:(((&((ws) # "rat_line_angle_workspace" ->ₛ "sub_tmp2"))
               # Ptr |-> v1)) in
  let dup2 :=
    constr:(((&((ws) # "rat_line_angle_workspace" ->ₛ "sub_tmp2"))
               # Ptr |-> v2)) in
  sep_lift_L (cons dup1 (cons dup2 nil));
  try rewrite !derivable1_sepcon_assoc1;
  sep_apply_l_atomic
    (dup_store_ptr
       (&((ws) # "rat_line_angle_workspace" ->ₛ "sub_tmp2"))
       v1 v2);
Intros_p Hfalse;
contradiction.

Ltac solve_left_keep_frame :=
  lazymatch goal with
  | |- ?x ** ?y |-- ?x =>
      sep_apply derivable1_sepcon_elim1
  end.

Lemma rat_poly_store_Z_to_undef_same_cap :
  forall p num_ptr den_ptr num_deg den_deg num den,
    poly_arith_model.rat_poly_store_Z
      p num_ptr den_ptr num_deg den_deg num den |--
    poly_arith_model.rat_poly_store_undef_Z
      p num_ptr den_ptr num_deg den_deg num_deg den_deg.
Proof.
  intros.
  unfold poly_arith_model.rat_poly_store_Z,
    poly_arith_model.rat_poly_store_undef_Z.
  sep_apply IntArray.full_to_undef_full.
  sep_apply IntArray.full_to_undef_full.
  repeat cancel.
Qed.

Lemma rat_angle_store_pack_workspace_out_Z :
  forall ws out_det_num out_det_den out_dot_num out_dot_den
         det_num_deg det_den_deg dot_num_deg dot_den_deg
         det_num det_den dot_num dot_den,
    poly_arith_model.rat_poly_store_Z
      (&(ws # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det"))
      out_det_num out_det_den det_num_deg det_den_deg det_num det_den **
    poly_arith_model.rat_poly_store_Z
      (&(ws # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot"))
      out_dot_num out_dot_den dot_num_deg dot_den_deg dot_num dot_den |--
    poly_arith_model.rat_angle_store_Z
      (&(ws # "rat_line_angle_workspace" ->ₛ "out"))
      out_det_num out_det_den out_dot_num out_dot_den
      det_num_deg det_den_deg dot_num_deg dot_den_deg
      det_num det_den dot_num dot_den.
Proof.
  intros.
  unfold poly_arith_model.rat_angle_store_Z.
  rewrite addr_of_arrow_field.
  rewrite addr_of_arrow_field.
  setoid_rewrite eval_addr.
  repeat cancel.
Qed.

Lemma rat_angle_store_pack_workspace_out_dot_first_Z :
  forall ws out_det_num out_det_den out_dot_num out_dot_den
         det_num_deg det_den_deg dot_num_deg dot_den_deg
         det_num det_den dot_num dot_den,
    poly_arith_model.rat_poly_store_Z
      (&(ws # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot"))
      out_dot_num out_dot_den dot_num_deg dot_den_deg dot_num dot_den **
    poly_arith_model.rat_poly_store_Z
      (&(ws # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det"))
      out_det_num out_det_den det_num_deg det_den_deg det_num det_den |--
    poly_arith_model.rat_angle_store_Z
      (&(ws # "rat_line_angle_workspace" ->ₛ "out"))
      out_det_num out_det_den out_dot_num out_dot_den
      det_num_deg det_den_deg dot_num_deg dot_den_deg
      det_num det_den dot_num dot_den.
Proof.
  intros.
  unfold poly_arith_model.rat_angle_store_Z.
  rewrite addr_of_arrow_field.
  rewrite addr_of_arrow_field.
  setoid_rewrite eval_addr.
  repeat cancel.
Qed.

Lemma angle_undef_unpack_dot_det_Z :
  forall ws out_det_num out_det_den out_dot_num out_dot_den
         old_out_det_num_deg old_out_det_den_deg
         old_out_dot_num_deg old_out_dot_den_deg
         det_num_cap det_den_cap dot_num_cap dot_den_cap,
    poly_arith_model.rat_angle_store_undef_Z
      &(ws # "rat_line_angle_workspace" ->ₛ "out")
      out_det_num out_det_den out_dot_num out_dot_den
      old_out_det_num_deg old_out_det_den_deg
      old_out_dot_num_deg old_out_dot_den_deg
      det_num_cap det_den_cap dot_num_cap dot_den_cap |--
    poly_arith_model.rat_poly_store_undef_Z
      &(ws # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot")
      out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg
      dot_num_cap dot_den_cap **
    poly_arith_model.rat_poly_store_undef_Z
      &(ws # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det")
      out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg
      det_num_cap det_den_cap.
Proof.
  intros.
  unfold poly_arith_model.rat_angle_store_undef_Z.
  repeat rewrite addr_of_arrow_field.
  setoid_rewrite eval_addr.
  repeat cancel.
Qed.

Lemma line_store_unpack_ABC_Z :
  forall l a_num a_den b_num b_den c_num c_den n m
         la_num la_den lb_num lb_den lc_num lc_den,
    poly_arith_model.rat_line_store_Z
      l a_num a_den b_num b_den c_num c_den
      n m la_num la_den lb_num lb_den lc_num lc_den |--
    poly_arith_model.rat_poly_store_Z
      &(l # "rat_line" ->ₛ "A") a_num a_den n m la_num la_den **
    poly_arith_model.rat_poly_store_Z
      &(l # "rat_line" ->ₛ "B") b_num b_den n m lb_num lb_den **
    poly_arith_model.rat_poly_store_Z
      &(l # "rat_line" ->ₛ "C") c_num c_den n m lc_num lc_den.
Proof.
  intros.
  unfold poly_arith_model.rat_line_store_Z.
  repeat cancel.
Qed.

Lemma line_angle_dims_ok_call_Z :
  forall n m,
    line_angle_dims_ok_Z n m ->
    1 <= 2 * n - 1 /\
    1 <= 2 * m - 1 /\
    (2 * n + 2 * m - 3 < INT_MAX) /\
    (4 * m - 3 < INT_MAX).
Proof.
  intros.
  unfold line_angle_dims_ok_Z in H.
  lia.
Qed.

Lemma line_angle_input_wf_a1_b2_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m,
    line_angle_input_wf_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m ->
    rat_poly_pair_wf_Z a1_num a1_den b2_num b2_den n m.
Proof.
  intros.
  unfold line_angle_input_wf_Z in H.
  destruct H as [H1 [H2 _]].
  unfold rat_poly_pair_wf_Z in H1, H2 |- *.
  destruct H1 as [Ha1 _].
  destruct H2 as [_ Hb2].
  split; assumption.
Qed.

Lemma line_angle_input_wf_a2_b1_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m,
    line_angle_input_wf_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m ->
    rat_poly_pair_wf_Z a2_num a2_den b1_num b1_den n m.
Proof.
  intros.
  unfold line_angle_input_wf_Z in H.
  destruct H as [H1 [H2 _]].
  unfold rat_poly_pair_wf_Z in H1, H2 |- *.
  destruct H1 as [_ Hb1].
  destruct H2 as [Ha2 _].
  split; assumption.
Qed.

Lemma line_angle_input_wf_a1_a2_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m,
    line_angle_input_wf_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m ->
    rat_poly_pair_wf_Z a1_num a1_den a2_num a2_den n m.
Proof.
  intros.
  unfold line_angle_input_wf_Z in H.
  destruct H as [H1 [H2 _]].
  unfold rat_poly_pair_wf_Z in H1, H2 |- *.
  destruct H1 as [Ha1 _].
  destruct H2 as [Ha2 _].
  split; assumption.
Qed.

Lemma line_angle_input_wf_b1_b2_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m,
    line_angle_input_wf_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m ->
    rat_poly_pair_wf_Z b1_num b1_den b2_num b2_den n m.
Proof.
  intros.
  unfold line_angle_input_wf_Z in H.
  destruct H as [H1 [H2 _]].
  unfold rat_poly_pair_wf_Z in H1, H2 |- *.
  destruct H1 as [_ Hb1].
  destruct H2 as [_ Hb2].
  split; assumption.
Qed.

Lemma line_angle_all_int_safe_a1_b2_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den,
    line_angle_all_int_safe_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den ->
    poly_frac_mul_int_safe_Z a1_num a1_den b2_num b2_den.
Proof.
  intros.
  unfold line_angle_all_int_safe_Z in H.
  destruct H as [H _].
  unfold line_det_int_safe_Z in H.
  tauto.
Qed.

Lemma line_angle_all_int_safe_a2_b1_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den,
    line_angle_all_int_safe_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den ->
    poly_frac_mul_int_safe_Z a2_num a2_den b1_num b1_den.
Proof.
  intros.
  unfold line_angle_all_int_safe_Z in H.
  destruct H as [H _].
  unfold line_det_int_safe_Z in H.
  tauto.
Qed.

Lemma line_angle_all_int_safe_det_sub_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den,
    line_angle_all_int_safe_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den ->
    poly_frac_sub_int_safe_Z
      (poly_frac_mul_num_Z a1_num b2_num)
      (poly_frac_mul_den_Z a1_den b2_den)
      (poly_frac_mul_num_Z a2_num b1_num)
      (poly_frac_mul_den_Z a2_den b1_den).
Proof.
  intros.
  unfold line_angle_all_int_safe_Z in H.
  destruct H as [H _].
  unfold line_det_int_safe_Z in H.
  tauto.
Qed.

Lemma line_angle_all_int_safe_a1_a2_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den,
    line_angle_all_int_safe_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den ->
    poly_frac_mul_int_safe_Z a1_num a1_den a2_num a2_den.
Proof.
  intros.
  unfold line_angle_all_int_safe_Z in H.
  destruct H as [_ H].
  unfold line_dot_int_safe_Z in H.
  tauto.
Qed.

Lemma line_angle_all_int_safe_b1_b2_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den,
    line_angle_all_int_safe_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den ->
    poly_frac_mul_int_safe_Z b1_num b1_den b2_num b2_den.
Proof.
  intros.
  unfold line_angle_all_int_safe_Z in H.
  destruct H as [_ H].
  unfold line_dot_int_safe_Z in H.
  tauto.
Qed.

Lemma line_angle_all_int_safe_dot_add_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den,
    line_angle_all_int_safe_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den ->
    poly_frac_add_int_safe_Z
      (poly_frac_mul_num_Z a1_num a2_num)
      (poly_frac_mul_den_Z a1_den a2_den)
      (poly_frac_mul_num_Z b1_num b2_num)
      (poly_frac_mul_den_Z b1_den b2_den).
Proof.
  intros.
  unfold line_angle_all_int_safe_Z in H.
  destruct H as [_ H].
  unfold line_dot_int_safe_Z in H.
  tauto.
Qed.

Lemma line_angle_result_ok_intro_Z :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den n m,
    line_angle_dims_ok_Z n m ->
    line_angle_input_wf_Z
      a1_num a1_den b1_num b1_den
      a2_num a2_den b2_num b2_den n m ->
    line_angle_all_int_safe_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den ->
    line_angle_result_ok_Z
      a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
      (line_det_num_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den)
      (line_det_den_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den)
      (line_dot_num_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den)
      (line_dot_den_Z
         a1_num a1_den b1_num b1_den
         a2_num a2_den b2_num b2_den).
Proof.
  intros.
  unfold line_angle_result_ok_Z, line_angle_spec_R, line_angle_coeff_in_range_Z.
  destruct H0 as [[Ha1 Hb1] [[Ha2 Hb2] [_ _]]].
  destruct Ha1 as [Ha1_num [Ha1_den _]].
  destruct Hb1 as [Hb1_num [Hb1_den _]].
  destruct Ha2 as [Ha2_num [Ha2_den _]].
  destruct Hb2 as [Hb2_num [Hb2_den _]].
  split.
  - apply line_angle_spec_R_correct with (n := n) (m := m); try assumption.
    unfold line_angle_dims_ok_Z in H; lia.
    unfold line_angle_dims_ok_Z in H; lia.
  - unfold line_angle_all_int_safe_Z in H1.
    destruct H1 as [Hdet Hdot].
    unfold line_det_int_safe_Z in Hdet.
    unfold line_dot_int_safe_Z in Hdot.
    destruct Hdet as [_ [_ Hdet_sub]].
    destruct Hdot as [_ [_ Hdot_add]].
    destruct Hdet_sub as [_ [_ [Hdet_num Hdet_den_safe]]].
    destruct Hdot_add as [_ [_ [Hdot_num Hdot_den_safe]]].
    destruct Hdet_den_safe as [Hdet_den _].
    destruct Hdot_den_safe as [Hdot_den _].
    unfold line_det_num_Z, line_det_den_Z, line_dot_num_Z, line_dot_den_Z.
    unfold poly_frac_sub_den_Z, poly_frac_add_den_Z.
    split.
    + exact Hdet_num.
    + split.
      * exact Hdet_den.
      * split.
        -- exact Hdot_num.
        -- exact Hdot_den.
Qed.
