Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Reals.Reals.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Lra.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_arith_pure.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.poly_core_abs_lib.

Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.

Record rat_poly_val := mk_rat_poly_val {
  rpv_num : list Z;
  rpv_den : list Z
}.

Record rat_poly_workspace_val := mk_rat_poly_workspace_val {
  rpw_tmp1 : list Z;
  rpw_tmp2 : list Z;
  rpw_tmp3 : list Z
}.

Definition rat_poly_store_Z (p : addr) (v : rat_poly_val) : Assertion :=
  poly_store_Z (&(p # "rat_poly" ->ₛ "num")) (rpv_num v) **
  poly_store_Z (&(p # "rat_poly" ->ₛ "den")) (rpv_den v).

Definition rat_poly_mul_need_Z (a b : list Z) : Z :=
  Zlength a + Zlength b - 1.

Definition rat_poly_store_undef_Z (p : addr) : Assertion :=
  poly_store_undef_Z (&(p # "rat_poly" ->ₛ "num")) **
  poly_store_undef_Z (&(p # "rat_poly" ->ₛ "den")).

Definition rat_poly_workspace_store_Z
  (ws : addr) (v : rat_poly_workspace_val) : Assertion :=
  poly_store_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp1")) (rpw_tmp1 v) **
  poly_store_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp2")) (rpw_tmp2 v) **
  poly_store_undef_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp3")).

Definition rat_poly_workspace_undef_Z (ws : addr) : Assertion :=
  poly_store_undef_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp1")) **
  poly_store_undef_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp2")) **
  poly_store_undef_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp3")).

Definition rat_poly_add_val_Z (a b : rat_poly_val) : rat_poly_val :=
  mk_rat_poly_val
    (poly_add_val_Z
      (poly_mul_val_Z (rpv_num a) (rpv_den b))
      (poly_mul_val_Z (rpv_num b) (rpv_den a)))
    (poly_mul_val_Z (rpv_den a) (rpv_den b)).

Definition rat_poly_sub_val_Z (a b : rat_poly_val) : rat_poly_val :=
  mk_rat_poly_val
    (poly_sub_val_Z
      (poly_mul_val_Z (rpv_num a) (rpv_den b))
      (poly_mul_val_Z (rpv_num b) (rpv_den a)))
    (poly_mul_val_Z (rpv_den a) (rpv_den b)).

Definition rat_poly_mul_val_Z (a b : rat_poly_val) : rat_poly_val :=
  mk_rat_poly_val
    (poly_mul_val_Z (rpv_num a) (rpv_num b))
    (poly_mul_val_Z (rpv_den a) (rpv_den b)).

Definition rat_poly_div_val_Z (a b : rat_poly_val) : rat_poly_val :=
  mk_rat_poly_val
    (poly_mul_val_Z (rpv_num a) (rpv_den b))
    (poly_mul_val_Z (rpv_den a) (rpv_num b)).

Definition rat_poly_square_val_Z (a : rat_poly_val) : rat_poly_val :=
  mk_rat_poly_val
    (poly_square_val_Z (rpv_num a))
    (poly_square_val_Z (rpv_den a)).

Definition rat_poly_neg_val_Z (a : rat_poly_val) : rat_poly_val :=
  mk_rat_poly_val (poly_neg_val_Z (rpv_num a)) (poly_copy_val_Z (rpv_den a)).

Definition rat_poly_copy_val_Z (a : rat_poly_val) : rat_poly_val :=
  mk_rat_poly_val (poly_copy_val_Z (rpv_num a)) (poly_copy_val_Z (rpv_den a)).

Definition rat_poly_from_arrays_val_Z (num den : list Z) : rat_poly_val :=
  mk_rat_poly_val (poly_from_array_val_Z num) (poly_from_array_val_Z den).

Definition rat_poly_add_workspace_Z
  (ws : addr) (_ : rat_poly_workspace_val) (_ _ : rat_poly_val) : Assertion :=
  rat_poly_workspace_undef_Z ws.

Definition rat_poly_add_workspace_val_Z
  (_ : rat_poly_workspace_val) (a b : rat_poly_val) : rat_poly_workspace_val :=
  mk_rat_poly_workspace_val
    (poly_mul_val_Z (rpv_num a) (rpv_den b))
    (poly_mul_val_Z (rpv_num b) (rpv_den a))
    nil.

Definition rat_poly_add_workspace_result_Z
  (ws : addr) (a b : rat_poly_val) : Assertion :=
  poly_store_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp1"))
    (poly_mul_val_Z (rpv_num a) (rpv_den b)) **
  poly_store_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp2"))
    (poly_mul_val_Z (rpv_num b) (rpv_den a)) **
  poly_store_undef_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp3")).

Definition rat_poly_sub_workspace_Z
  (ws : addr) (_ : rat_poly_workspace_val) (_ _ : rat_poly_val) : Assertion :=
  rat_poly_workspace_undef_Z ws.

Definition rat_poly_sub_workspace_val_Z
  (_ : rat_poly_workspace_val) (a b : rat_poly_val) : rat_poly_workspace_val :=
  mk_rat_poly_workspace_val
    (poly_mul_val_Z (rpv_num a) (rpv_den b))
    (poly_mul_val_Z (rpv_num b) (rpv_den a))
    nil.

Definition rat_poly_sub_workspace_result_Z
  (ws : addr) (a b : rat_poly_val) : Assertion :=
  poly_store_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp1"))
    (poly_mul_val_Z (rpv_num a) (rpv_den b)) **
  poly_store_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp2"))
    (poly_mul_val_Z (rpv_num b) (rpv_den a)) **
  poly_store_undef_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp3")).

Definition rat_poly_eq_workspace_Z
  (ws : addr) (_ : rat_poly_workspace_val) (_ _ : rat_poly_val) : Assertion :=
  rat_poly_workspace_undef_Z ws.

Definition rat_poly_eq_workspace_val_Z
  (_ : rat_poly_workspace_val) (a b : rat_poly_val) : rat_poly_workspace_val :=
  mk_rat_poly_workspace_val
    (poly_mul_val_Z (rpv_num a) (rpv_den b))
    (poly_mul_val_Z (rpv_num b) (rpv_den a))
    nil.

Definition rat_poly_eq_workspace_result_Z
  (ws : addr) (a b : rat_poly_val) : Assertion :=
  poly_store_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp1"))
    (poly_mul_val_Z (rpv_num a) (rpv_den b)) **
  poly_store_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp2"))
    (poly_mul_val_Z (rpv_num b) (rpv_den a)) **
  poly_store_undef_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "tmp3")).

Definition rat_poly_add_guard_Z (a b : rat_poly_val) : Prop :=
  poly_mul_guard_Z (rpv_num a) (rpv_den b) /\
  poly_mul_guard_Z (rpv_num b) (rpv_den a) /\
  poly_add_guard_Z
    (poly_mul_val_Z (rpv_num a) (rpv_den b))
    (poly_mul_val_Z (rpv_num b) (rpv_den a)) /\
  poly_mul_guard_Z (rpv_den a) (rpv_den b).

Definition rat_poly_sub_guard_Z (a b : rat_poly_val) : Prop :=
  poly_mul_guard_Z (rpv_num a) (rpv_den b) /\
  poly_mul_guard_Z (rpv_num b) (rpv_den a) /\
  poly_sub_guard_Z
    (poly_mul_val_Z (rpv_num a) (rpv_den b))
    (poly_mul_val_Z (rpv_num b) (rpv_den a)) /\
  poly_mul_guard_Z (rpv_den a) (rpv_den b).

Definition rat_poly_mul_guard_Z (a b : rat_poly_val) : Prop :=
  poly_mul_guard_Z (rpv_num a) (rpv_num b) /\
  poly_mul_guard_Z (rpv_den a) (rpv_den b).

Definition rat_poly_div_guard_Z (a b : rat_poly_val) : Prop :=
  poly_mul_guard_Z (rpv_num a) (rpv_den b) /\
  poly_mul_guard_Z (rpv_den a) (rpv_num b).

Definition rat_poly_square_guard_Z (a : rat_poly_val) : Prop :=
  poly_square_guard_Z (rpv_num a) /\
  poly_square_guard_Z (rpv_den a).

Definition rat_poly_neg_guard_Z (a : rat_poly_val) : Prop :=
  poly_neg_guard_Z (rpv_num a).

Definition rat_poly_from_arrays_guard_Z (num den : list Z) : Prop :=
  poly_from_array_guard_Z num /\
  poly_from_array_guard_Z den /\
  poly_nonzero_Z den.

Definition rat_poly_eq_guard_Z (a b : rat_poly_val) : Prop :=
  poly_mul_guard_Z (rpv_num a) (rpv_den b) /\
  poly_mul_guard_Z (rpv_num b) (rpv_den a).

Definition rat_poly_eq_coeff_Z (a b : rat_poly_val) : Prop :=
  poly_eq_coeff_Z
    (poly_mul_val_Z (rpv_num a) (rpv_den b))
    (poly_mul_val_Z (rpv_num b) (rpv_den a)).

Definition rat_poly_neq_coeff_Z (a b : rat_poly_val) : Prop :=
  poly_neq_coeff_Z
    (poly_mul_val_Z (rpv_num a) (rpv_den b))
    (poly_mul_val_Z (rpv_num b) (rpv_den a)).

Definition rat_poly_zero_spec_R (a : rat_poly_val) : Prop :=
  forall x : R,
    poly_eval_R (rpv_num a) x = 0%R.

Definition rat_poly_eq_spec_R (a b : rat_poly_val) : Prop :=
  forall x : R,
    (poly_eval_R (rpv_num a) x * poly_eval_R (rpv_den b) x =
     poly_eval_R (rpv_num b) x * poly_eval_R (rpv_den a) x)%R.

Definition rat_poly_add_spec_R (a b r : rat_poly_val) : Prop :=
  (forall x : R,
      poly_eval_R (rpv_num r) x =
      (poly_eval_R (rpv_num a) x * poly_eval_R (rpv_den b) x +
       poly_eval_R (rpv_num b) x * poly_eval_R (rpv_den a) x)%R) /\
  (forall x : R,
      poly_eval_R (rpv_den r) x =
      (poly_eval_R (rpv_den a) x * poly_eval_R (rpv_den b) x)%R).

Definition rat_poly_sub_spec_R (a b r : rat_poly_val) : Prop :=
  (forall x : R,
      poly_eval_R (rpv_num r) x =
      (poly_eval_R (rpv_num a) x * poly_eval_R (rpv_den b) x -
       poly_eval_R (rpv_num b) x * poly_eval_R (rpv_den a) x)%R) /\
  (forall x : R,
      poly_eval_R (rpv_den r) x =
      (poly_eval_R (rpv_den a) x * poly_eval_R (rpv_den b) x)%R).

Definition rat_poly_mul_spec_R (a b r : rat_poly_val) : Prop :=
  (forall x : R,
      poly_eval_R (rpv_num r) x =
      (poly_eval_R (rpv_num a) x * poly_eval_R (rpv_num b) x)%R) /\
  (forall x : R,
      poly_eval_R (rpv_den r) x =
      (poly_eval_R (rpv_den a) x * poly_eval_R (rpv_den b) x)%R).

Definition rat_poly_div_spec_R (a b r : rat_poly_val) : Prop :=
  (forall x : R,
      poly_eval_R (rpv_num r) x =
      (poly_eval_R (rpv_num a) x * poly_eval_R (rpv_den b) x)%R) /\
  (forall x : R,
      poly_eval_R (rpv_den r) x =
      (poly_eval_R (rpv_den a) x * poly_eval_R (rpv_num b) x)%R).

Definition rat_poly_square_spec_R (a r : rat_poly_val) : Prop :=
  (forall x : R,
      poly_eval_R (rpv_num r) x =
      (poly_eval_R (rpv_num a) x * poly_eval_R (rpv_num a) x)%R) /\
  (forall x : R,
      poly_eval_R (rpv_den r) x =
      (poly_eval_R (rpv_den a) x * poly_eval_R (rpv_den a) x)%R).

Definition rat_poly_neg_spec_R (a r : rat_poly_val) : Prop :=
  (forall x : R,
      poly_eval_R (rpv_num r) x =
      (- poly_eval_R (rpv_num a) x)%R) /\
  (forall x : R,
      poly_eval_R (rpv_den r) x =
      poly_eval_R (rpv_den a) x).

Definition rat_poly_copy_spec_R (a r : rat_poly_val) : Prop :=
  (forall x : R,
      poly_eval_R (rpv_num r) x =
      poly_eval_R (rpv_num a) x) /\
  (forall x : R,
      poly_eval_R (rpv_den r) x =
      poly_eval_R (rpv_den a) x).

Definition rat_poly_from_arrays_spec_Z
  (num den : list Z) (r : rat_poly_val) : Prop :=
  r = rat_poly_from_arrays_val_Z num den /\
  poly_nonzero_Z den /\
  rat_poly_copy_spec_R (mk_rat_poly_val num den) r.

Definition rat_poly_is_zero_spec_R (a : rat_poly_val) (r : Z) : Prop :=
  0 <= r <= 1 /\
  (r = 1 <-> poly_zero_Z (rpv_num a)) /\
  (r = 0 <-> poly_nonzero_Z (rpv_num a)) /\
  (r = 1 -> rat_poly_zero_spec_R a).

Definition rat_poly_eq_result_spec_R
  (a b : rat_poly_val) (r : Z) : Prop :=
  0 <= r <= 1 /\
  (r = 1 <-> rat_poly_eq_coeff_Z a b) /\
  (r = 0 <-> rat_poly_neq_coeff_Z a b) /\
  (r = 1 -> rat_poly_eq_spec_R a b).

Lemma rat_poly_store_to_undef_Z : forall p v,
  rat_poly_store_Z p v |-- rat_poly_store_undef_Z p.
Proof.
  intros p v.
  unfold rat_poly_store_Z, rat_poly_store_undef_Z.
  apply derivable1_sepcon_mono.
  - apply poly_store_to_undef_Z.
  - apply poly_store_to_undef_Z.
Qed.

Lemma rat_poly_workspace_store_to_undef_Z : forall ws v,
  rat_poly_workspace_store_Z ws v |-- rat_poly_workspace_undef_Z ws.
Proof.
  intros ws v.
  unfold rat_poly_workspace_store_Z, rat_poly_workspace_undef_Z.
  sep_apply poly_store_to_undef_Z.
  sep_apply poly_store_to_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_poly_add_workspace_result_to_undef_Z : forall ws a b,
  rat_poly_add_workspace_result_Z ws a b |-- rat_poly_workspace_undef_Z ws.
Proof.
  intros ws a b.
  unfold rat_poly_add_workspace_result_Z, rat_poly_workspace_undef_Z.
  sep_apply poly_store_to_undef_Z.
  sep_apply poly_store_to_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_poly_sub_workspace_result_to_undef_Z : forall ws a b,
  rat_poly_sub_workspace_result_Z ws a b |-- rat_poly_workspace_undef_Z ws.
Proof.
  intros ws a b.
  unfold rat_poly_sub_workspace_result_Z, rat_poly_workspace_undef_Z.
  sep_apply poly_store_to_undef_Z.
  sep_apply poly_store_to_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_poly_eq_workspace_result_to_undef_Z : forall ws a b,
  rat_poly_eq_workspace_result_Z ws a b |-- rat_poly_workspace_undef_Z ws.
Proof.
  intros ws a b.
  unfold rat_poly_eq_workspace_result_Z, rat_poly_workspace_undef_Z.
  sep_apply poly_store_to_undef_Z.
  sep_apply poly_store_to_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma rat_poly_eq_spec_R_refl : forall a,
  rat_poly_eq_spec_R a a.
Proof.
  intros a x.
  unfold rat_poly_eq_spec_R.
  ring.
Qed.

Lemma rat_poly_add_val_Z_spec_uncond : forall a b,
  rat_poly_add_spec_R a b (rat_poly_add_val_Z a b).
Proof.
  intros a b.
  unfold rat_poly_add_spec_R, rat_poly_add_val_Z.
  apply poly_frac_add_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_sub_val_Z_spec_uncond : forall a b,
  rat_poly_sub_spec_R a b (rat_poly_sub_val_Z a b).
Proof.
  intros a b.
  unfold rat_poly_sub_spec_R, rat_poly_sub_val_Z.
  apply poly_frac_sub_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_mul_val_Z_spec_uncond : forall a b,
  rat_poly_mul_spec_R a b (rat_poly_mul_val_Z a b).
Proof.
  intros a b.
  unfold rat_poly_mul_spec_R, rat_poly_mul_val_Z.
  apply poly_frac_mul_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_div_val_Z_spec_uncond : forall a b,
  rat_poly_div_spec_R a b (rat_poly_div_val_Z a b).
Proof.
  intros a b.
  unfold rat_poly_div_spec_R, rat_poly_div_val_Z.
  apply poly_frac_div_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_square_val_Z_spec_uncond : forall a,
  rat_poly_square_spec_R a (rat_poly_square_val_Z a).
Proof.
  intros a.
  unfold rat_poly_square_spec_R, rat_poly_square_val_Z,
         poly_square_val_Z.
  apply poly_frac_mul_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_add_val_Z_spec : forall a b,
  rat_poly_add_guard_Z a b ->
  rat_poly_add_spec_R a b (rat_poly_add_val_Z a b).
Proof.
  intros a b Hguard.
  unfold rat_poly_add_guard_Z in Hguard.
  destruct Hguard as (Hmul1 & Hmul2 & _ & Hden).
  unfold rat_poly_add_spec_R, rat_poly_add_val_Z.
  apply poly_frac_add_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_sub_val_Z_spec : forall a b,
  rat_poly_sub_guard_Z a b ->
  rat_poly_sub_spec_R a b (rat_poly_sub_val_Z a b).
Proof.
  intros a b Hguard.
  unfold rat_poly_sub_guard_Z in Hguard.
  destruct Hguard as (Hmul1 & Hmul2 & _ & Hden).
  unfold rat_poly_sub_spec_R, rat_poly_sub_val_Z.
  apply poly_frac_sub_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_mul_val_Z_spec : forall a b,
  rat_poly_mul_guard_Z a b ->
  rat_poly_mul_spec_R a b (rat_poly_mul_val_Z a b).
Proof.
  intros a b Hguard.
  unfold rat_poly_mul_guard_Z in Hguard.
  destruct Hguard as (Hnum & Hden).
  unfold rat_poly_mul_spec_R, rat_poly_mul_val_Z.
  apply poly_frac_mul_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_div_val_Z_spec : forall a b,
  rat_poly_div_guard_Z a b ->
  rat_poly_div_spec_R a b (rat_poly_div_val_Z a b).
Proof.
  intros a b Hguard.
  unfold rat_poly_div_guard_Z in Hguard.
  destruct Hguard as (Hnum & Hden).
  unfold rat_poly_div_spec_R, rat_poly_div_val_Z.
  apply poly_frac_div_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_square_val_Z_spec : forall a,
  rat_poly_square_guard_Z a ->
  rat_poly_square_spec_R a (rat_poly_square_val_Z a).
Proof.
  intros a Hguard.
  unfold rat_poly_square_guard_Z in Hguard.
  destruct Hguard as (Hnum & Hden).
  unfold rat_poly_square_spec_R, rat_poly_square_val_Z,
         poly_square_val_Z.
  apply poly_frac_mul_spec_R_intro.
  - apply poly_mul_val_Z_spec_R.
  - apply poly_mul_val_Z_spec_R.
Qed.

Lemma rat_poly_neg_val_Z_spec : forall a,
  rat_poly_neg_guard_Z a ->
  rat_poly_neg_spec_R a (rat_poly_neg_val_Z a).
Proof.
  intros a Hguard.
  unfold rat_poly_neg_guard_Z in Hguard.
  unfold rat_poly_neg_spec_R, rat_poly_neg_val_Z.
  simpl.
  split.
  - apply poly_neg_val_Z_spec_R.
  - apply poly_copy_val_Z_spec_R.
Qed.

Lemma rat_poly_copy_val_Z_spec : forall a,
  rat_poly_copy_spec_R a (rat_poly_copy_val_Z a).
Proof.
  intros a.
  unfold rat_poly_copy_spec_R, rat_poly_copy_val_Z.
  simpl.
  split; apply poly_copy_val_Z_spec_R.
Qed.

Lemma rat_poly_from_arrays_val_Z_spec : forall num den,
  rat_poly_from_arrays_guard_Z num den ->
  rat_poly_from_arrays_spec_Z num den
    (rat_poly_from_arrays_val_Z num den).
Proof.
  intros num den Hguard.
  unfold rat_poly_from_arrays_guard_Z in Hguard.
  destruct Hguard as (_ & _ & Hden).
  unfold rat_poly_from_arrays_spec_Z, rat_poly_from_arrays_val_Z.
  split.
  - reflexivity.
  - split.
    + exact Hden.
    + split; intros x; reflexivity.
Qed.

Lemma rat_poly_is_zero_spec_R_intro : forall a r,
  poly_is_zero_result_spec_R (rpv_num a) r ->
  rat_poly_is_zero_spec_R a r.
Proof.
  intros a r H.
  unfold rat_poly_is_zero_spec_R.
  unfold poly_is_zero_result_spec_R in H.
  destruct H as (Hrange & Hone & Hzero & Hsem).
  split.
  - exact Hrange.
  - split.
    + exact Hone.
    + split.
      * exact Hzero.
      * intros Hr.
        apply Hsem.
        exact Hr.
Qed.

Lemma rat_poly_eq_result_spec_R_intro : forall a b r,
  rat_poly_eq_guard_Z a b ->
  poly_eq_result_spec_R
    (poly_mul_val_Z (rpv_num a) (rpv_den b))
    (poly_mul_val_Z (rpv_num b) (rpv_den a)) r ->
  rat_poly_eq_result_spec_R a b r.
Proof.
  intros a b r Hguard H.
  unfold rat_poly_eq_result_spec_R.
  unfold poly_eq_result_spec_R in H.
  destruct H as (Hrange & Heq & Hneq & Hsem).
  split.
  - exact Hrange.
  - split.
    + exact Heq.
    + split.
      * exact Hneq.
      * intros Hr.
        unfold rat_poly_eq_spec_R.
        intros x.
        specialize (Hsem Hr x).
        unfold rat_poly_eq_guard_Z in Hguard.
        destruct Hguard as (Hleft & Hright).
        pose proof (poly_mul_val_Z_spec_R (rpv_num a) (rpv_den b) x) as Hmul_left.
        pose proof (poly_mul_val_Z_spec_R (rpv_num b) (rpv_den a) x) as Hmul_right.
        rewrite Hmul_left, Hmul_right in Hsem.
        exact Hsem.
Qed.

Lemma poly_zero_Z_eval_R_zero :
  forall p x,
    poly_zero_Z p ->
    poly_eval_R p x = 0%R.
Proof.
  intros p x Hzero.
  replace p with (zeros (Zlength p)).
  - unfold zeros.
    apply poly_eval_R_repeat_zero.
  - apply (proj2 (list_eq_ext _ _ 0)).
    split.
    + rewrite zeros_Zlength by apply Zlength_nonneg.
      lia.
    + intros i Hi.
      rewrite zeros_Zlength in Hi by apply Zlength_nonneg.
      rewrite Hzero by exact Hi.
      unfold zeros.
      rewrite Znth_repeat.
      reflexivity.
Qed.

Lemma rat_poly_zero_Z_sem : forall a,
  poly_zero_Z (rpv_num a) ->
  rat_poly_zero_spec_R a.
Proof.
  intros a Hzero x.
  unfold rat_poly_zero_spec_R.
  apply poly_zero_Z_eval_R_zero.
  exact Hzero.
Qed.

Lemma rat_poly_is_zero_spec_R_sem : forall a,
  rat_poly_is_zero_spec_R a 1 ->
  rat_poly_zero_spec_R a.
Proof.
  intros a Hzero.
  unfold rat_poly_is_zero_spec_R in Hzero.
  destruct Hzero as (_ & _ & _ & H1).
  apply H1.
  reflexivity.
Qed.

Lemma poly_eq_coeff_Z_eval_R_eq :
  forall p q x,
    poly_eq_coeff_Z p q ->
    poly_eval_R p x = poly_eval_R q x.
Proof.
  intros p q x Heq.
  unfold poly_eq_coeff_Z in Heq.
  pose proof (poly_zero_Z_eval_R_zero (poly_sub_val_Z p q) x Heq) as Hzero.
  pose proof (poly_sub_val_Z_spec_R p q x) as Hsub.
  lra.
Qed.

Lemma rat_poly_eq_coeff_Z_sem : forall a b,
  rat_poly_eq_guard_Z a b ->
  rat_poly_eq_coeff_Z a b ->
  rat_poly_eq_spec_R a b.
Proof.
  intros a b Hguard Heq x.
  unfold rat_poly_eq_spec_R.
  unfold rat_poly_eq_coeff_Z in Heq.
  unfold rat_poly_eq_guard_Z in Hguard.
  destruct Hguard as (Hleft & Hright).
  pose proof (
    poly_zero_Z_eval_R_zero
      (poly_sub_val_Z
        (poly_mul_val_Z (rpv_num a) (rpv_den b))
        (poly_mul_val_Z (rpv_num b) (rpv_den a)))
      x Heq
  ) as Hzero.
  pose proof (
    poly_sub_val_Z_spec_R
      (poly_mul_val_Z (rpv_num a) (rpv_den b))
      (poly_mul_val_Z (rpv_num b) (rpv_den a))
      x
  ) as Hsub.
  pose proof (
    poly_mul_val_Z_spec_R (rpv_num a) (rpv_den b) x
  ) as Hmul_left.
  pose proof (
    poly_mul_val_Z_spec_R (rpv_num b) (rpv_den a) x
  ) as Hmul_right.
  rewrite Hzero in Hsub.
  rewrite Hmul_left, Hmul_right in Hsub.
  lra.
Qed.

Lemma rat_poly_eq_result_spec_R_sem : forall a b,
  rat_poly_eq_result_spec_R a b 1 ->
  rat_poly_eq_spec_R a b.
Proof.
  intros a b Heq.
  unfold rat_poly_eq_result_spec_R in Heq.
  destruct Heq as (_ & _ & _ & H1).
  apply H1.
  reflexivity.
Qed.

Lemma rat_poly_is_zero_spec_R_zero_sem : forall a,
  rat_poly_is_zero_spec_R a 0 ->
  poly_nonzero_Z (rpv_num a).
Proof.
  intros a Hzero.
  unfold rat_poly_is_zero_spec_R in Hzero.
  destruct Hzero as (_ & _ & H0 & _).
  apply H0.
  reflexivity.
Qed.

Lemma rat_poly_eq_result_spec_R_zero_sem : forall a b,
  rat_poly_eq_result_spec_R a b 0 ->
  rat_poly_neq_coeff_Z a b.
Proof.
  intros a b Heq.
  unfold rat_poly_eq_result_spec_R in Heq.
  destruct Heq as (_ & _ & H0 & _).
  apply H0.
  reflexivity.
Qed.
