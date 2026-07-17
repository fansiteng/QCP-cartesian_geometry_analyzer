Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Reals.Reals.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Lra.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import IntLib.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_geometry.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_ops_lib.

Local Open Scope Z_scope.

Definition rat_poly_max_Z (a b : Z) : Z := Z.max a b.

Definition poly_neg_Z (l : list Z) : list Z :=
  map Z.opp l.

Definition poly_pad_Z (l : list Z) (n : Z) : list Z :=
  l ++ zeros (n - Zlength l).

Definition rat_frac_eval_R (num den : list Z) (x : R) : R :=
  (poly_eval_R num x / poly_eval_R den x)%R.

Definition rat_frac_defined_R (num den : list Z) (x : R) : Prop :=
  poly_eval_R den x <> 0%R.

Definition rat_poly_const_spec_R (num den : list Z) (c : R) : Prop :=
  forall x : R, poly_eval_R num x = (c * poly_eval_R den x)%R.

Definition rat_poly_one_spec_R (num den : list Z) : Prop :=
  rat_poly_const_spec_R num den 1%R.

Definition rat_poly_two_spec_R (num den : list Z) : Prop :=
  rat_poly_const_spec_R num den 2%R.

Lemma poly_eval_R_poly_pad_Z :
  forall l n x,
    poly_eval_R (poly_pad_Z l n) x = poly_eval_R l x.
Proof.
  intros.
  unfold poly_pad_Z, zeros.
  apply poly_eval_R_app_repeat_zero.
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

Definition poly_neg_int_safe_Z (l : list Z) : Prop :=
  forall k, 0 <= k < Zlength l ->
    INT_MIN <= - Znth k l 0 <= INT_MAX.

Definition rat_poly_neg_call_ready_Z
  (num den : list Z) (n m : Z) : Prop :=
  1 <= n /\
  1 <= m /\
  n < INT_MAX /\
  m < INT_MAX /\
  rat_poly_wf_Z num den n m /\
  poly_neg_int_safe_Z num.

Definition rat_poly_neg_spec_R
  (num den out_num out_den : list Z) : Prop :=
  out_num = poly_neg_Z num /\
  out_den = den /\
  (forall x,
      poly_eval_R out_num x = (- poly_eval_R num x)%R /\
      poly_eval_R out_den x = poly_eval_R den x).

Lemma rat_poly_neg_eval_R :
  forall num den out_num out_den x,
    rat_poly_neg_spec_R num den out_num out_den ->
    rat_frac_defined_R num den x ->
    rat_frac_eval_R out_num out_den x =
      (- rat_frac_eval_R num den x)%R.
Proof.
  intros num den out_num out_den x Hspec Hden_nonzero.
  destruct Hspec as [_ [_ Hsem]].
  specialize (Hsem x).
  destruct Hsem as [Hnum Hden].
  unfold rat_frac_defined_R in Hden_nonzero.
  unfold rat_frac_eval_R.
  rewrite Hnum, Hden.
  field; auto.
Qed.

Definition rat_poly_pad_call_ready_Z
  (num den : list Z) (n m target_num target_den : Z) : Prop :=
  1 <= n /\
  1 <= m /\
  n <= target_num /\
  m <= target_den /\
  target_num < INT_MAX /\
  target_den < INT_MAX /\
  rat_poly_wf_Z num den n m.

Definition rat_poly_pad_spec_R
  (num den : list Z) (target_num target_den : Z)
  (out_num out_den : list Z) : Prop :=
  out_num = poly_pad_Z num target_num /\
  out_den = poly_pad_Z den target_den /\
  (forall x,
      poly_eval_R out_num x = poly_eval_R num x /\
      poly_eval_R out_den x = poly_eval_R den x).

Lemma rat_poly_pad_eval_R :
  forall num den target_num target_den out_num out_den x,
    rat_poly_pad_spec_R num den target_num target_den out_num out_den ->
    rat_frac_eval_R out_num out_den x =
      rat_frac_eval_R num den x.
Proof.
  intros num den target_num target_den out_num out_den x Hspec.
  destruct Hspec as [_ [_ Hsem]].
  specialize (Hsem x).
  destruct Hsem as [Hnum Hden].
  unfold rat_frac_eval_R.
  rewrite Hnum, Hden.
  reflexivity.
Qed.

Definition rat_poly_general_num_deg_Z (an bn : Z) : Z :=
  rat_poly_max_Z an bn.

Definition rat_poly_general_den_deg_Z (am bm : Z) : Z :=
  rat_poly_max_Z am bm.

Definition rat_poly_general_pad_num_Z (num : list Z) (an bn : Z) : list Z :=
  poly_pad_Z num (rat_poly_general_num_deg_Z an bn).

Definition rat_poly_general_pad_den_Z (den : list Z) (am bm : Z) : list Z :=
  poly_pad_Z den (rat_poly_general_den_deg_Z am bm).

Definition rat_poly_pad_pair_call_ready_Z
  (a_num a_den b_num b_den : list Z) (an am bn bm : Z) : Prop :=
  rat_poly_pad_call_ready_Z
    a_num a_den an am
    (rat_poly_general_num_deg_Z an bn)
    (rat_poly_general_den_deg_Z am bm) /\
  rat_poly_pad_call_ready_Z
    b_num b_den bn bm
    (rat_poly_general_num_deg_Z an bn)
    (rat_poly_general_den_deg_Z am bm).

Definition rat_poly_pad_pair_spec_R
  (a_num a_den b_num b_den : list Z) (an am bn bm : Z)
  (lhs_num lhs_den rhs_num rhs_den : list Z) : Prop :=
  lhs_num = rat_poly_general_pad_num_Z a_num an bn /\
  lhs_den = rat_poly_general_pad_den_Z a_den am bm /\
  rhs_num = rat_poly_general_pad_num_Z b_num an bn /\
  rhs_den = rat_poly_general_pad_den_Z b_den am bm /\
  (forall x,
      poly_eval_R lhs_num x = poly_eval_R a_num x /\
      poly_eval_R lhs_den x = poly_eval_R a_den x /\
      poly_eval_R rhs_num x = poly_eval_R b_num x /\
      poly_eval_R rhs_den x = poly_eval_R b_den x).

Lemma rat_poly_pad_pair_eval_R :
  forall a_num a_den b_num b_den an am bn bm
         lhs_num lhs_den rhs_num rhs_den x,
    rat_poly_pad_pair_spec_R
      a_num a_den b_num b_den an am bn bm
      lhs_num lhs_den rhs_num rhs_den ->
    rat_frac_eval_R lhs_num lhs_den x =
      rat_frac_eval_R a_num a_den x /\
    rat_frac_eval_R rhs_num rhs_den x =
      rat_frac_eval_R b_num b_den x.
Proof.
  intros a_num a_den b_num b_den an am bn bm
         lhs_num lhs_den rhs_num rhs_den x Hspec.
  destruct Hspec as [_ [_ [_ [_ Hsem]]]].
  specialize (Hsem x).
  destruct Hsem as [Hlhs_num [Hlhs_den [Hrhs_num Hrhs_den]]].
  unfold rat_frac_eval_R.
  split; rewrite ?Hlhs_num, ?Hlhs_den, ?Hrhs_num, ?Hrhs_den; reflexivity.
Qed.

Definition rat_poly_add_general_call_ready_Z
  (a_num a_den b_num b_den : list Z) (an am bn bm : Z) : Prop :=
  rat_poly_pad_pair_call_ready_Z a_num a_den b_num b_den an am bn bm /\
  poly_frac_add_call_ready_Z
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm)
    (rat_poly_general_num_deg_Z an bn)
    (rat_poly_general_den_deg_Z am bm).

Definition rat_poly_sub_general_call_ready_Z
  (a_num a_den b_num b_den : list Z) (an am bn bm : Z) : Prop :=
  rat_poly_pad_pair_call_ready_Z a_num a_den b_num b_den an am bn bm /\
  poly_frac_sub_call_ready_Z
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm)
    (rat_poly_general_num_deg_Z an bn)
    (rat_poly_general_den_deg_Z am bm).

Definition rat_poly_mul_general_call_ready_Z
  (a_num a_den b_num b_den : list Z) (an am bn bm : Z) : Prop :=
  rat_poly_pad_pair_call_ready_Z a_num a_den b_num b_den an am bn bm /\
  poly_frac_mul_call_ready_Z
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm)
    (rat_poly_general_num_deg_Z an bn)
    (rat_poly_general_den_deg_Z am bm).

Definition rat_poly_square_general_call_ready_Z
  (a_num a_den : list Z) (an am : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z a_num a_den a_num a_den an am an am.

Definition rat_poly_div_general_call_ready_Z
  (a_num a_den b_num b_den : list Z) (an am bn bm : Z) : Prop :=
  rat_poly_pad_pair_call_ready_Z a_num a_den b_num b_den an am bn bm /\
  poly_frac_div_call_ready_Z
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm)
    (rat_poly_general_num_deg_Z an bn)
    (rat_poly_general_den_deg_Z am bm).

Definition rat_poly_add_general_num_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_den_deg_Z am bm - 1.

Definition rat_poly_add_general_den_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_den_deg_Z am bm + rat_poly_general_den_deg_Z am bm - 1.

Definition rat_poly_sub_general_num_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_add_general_num_deg_Z an am bn bm.

Definition rat_poly_sub_general_den_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_add_general_den_deg_Z an am bn bm.

Definition rat_poly_mul_general_num_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_num_deg_Z an bn - 1.

Definition rat_poly_mul_general_den_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_den_deg_Z am bm + rat_poly_general_den_deg_Z am bm - 1.

Definition rat_poly_square_general_num_deg_Z (an am : Z) : Z :=
  an + an - 1.

Definition rat_poly_square_general_den_deg_Z (an am : Z) : Z :=
  am + am - 1.

Definition rat_poly_div_general_num_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_den_deg_Z am bm - 1.

Definition rat_poly_div_general_den_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_den_deg_Z am bm + rat_poly_general_num_deg_Z an bn - 1.

Definition rat_poly_add_general_num_Z
  (a_num a_den b_num b_den : list Z) (an am bn bm : Z) : list Z :=
  poly_frac_add_num_Z
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm).

Definition rat_poly_add_general_den_Z
  (a_den b_den : list Z) (am bm : Z) : list Z :=
  poly_frac_add_den_Z
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_den_Z b_den am bm).

Definition rat_poly_sub_general_num_Z
  (a_num a_den b_num b_den : list Z) (an am bn bm : Z) : list Z :=
  poly_frac_sub_num_Z
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm).

Definition rat_poly_sub_general_den_Z
  (a_den b_den : list Z) (am bm : Z) : list Z :=
  poly_frac_sub_den_Z
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_den_Z b_den am bm).

Definition rat_poly_mul_general_num_Z
  (a_num b_num : list Z) (an bn : Z) : list Z :=
  poly_frac_mul_num_Z
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_num_Z b_num an bn).

Definition rat_poly_mul_general_den_Z
  (a_den b_den : list Z) (am bm : Z) : list Z :=
  poly_frac_mul_den_Z
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_den_Z b_den am bm).

Definition rat_poly_div_general_num_Z
  (a_num b_den : list Z) (an am bn bm : Z) : list Z :=
  poly_frac_div_num_Z
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm).

Definition rat_poly_div_general_den_Z
  (a_den b_num : list Z) (an am bn bm : Z) : list Z :=
  poly_frac_div_den_Z
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn).

Definition rat_poly_add_general_spec_R
  (a_num a_den b_num b_den out_num out_den : list Z) (an am bn bm : Z) : Prop :=
  out_num = rat_poly_add_general_num_Z a_num a_den b_num b_den an am bn bm /\
  out_den = rat_poly_add_general_den_Z a_den b_den am bm /\
  poly_frac_add_spec_R
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm)
    out_num out_den.

Definition rat_poly_sub_general_spec_R
  (a_num a_den b_num b_den out_num out_den : list Z) (an am bn bm : Z) : Prop :=
  out_num = rat_poly_sub_general_num_Z a_num a_den b_num b_den an am bn bm /\
  out_den = rat_poly_sub_general_den_Z a_den b_den am bm /\
  poly_frac_sub_spec_R
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm)
    out_num out_den.

Definition rat_poly_mul_general_spec_R
  (a_num a_den b_num b_den out_num out_den : list Z) (an am bn bm : Z) : Prop :=
  out_num = rat_poly_mul_general_num_Z a_num b_num an bn /\
  out_den = rat_poly_mul_general_den_Z a_den b_den am bm /\
  poly_frac_mul_spec_R
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm)
    out_num out_den.

Definition rat_poly_square_general_spec_R
  (a_num a_den out_num out_den : list Z) (an am : Z) : Prop :=
  rat_poly_mul_general_spec_R
    a_num a_den a_num a_den out_num out_den an am an am.

Definition rat_poly_div_general_spec_R
  (a_num a_den b_num b_den out_num out_den : list Z) (an am bn bm : Z) : Prop :=
  out_num = rat_poly_div_general_num_Z a_num b_den an am bn bm /\
  out_den = rat_poly_div_general_den_Z a_den b_num an am bn bm /\
  poly_frac_div_spec_R
    (rat_poly_general_pad_num_Z a_num an bn)
    (rat_poly_general_pad_den_Z a_den am bm)
    (rat_poly_general_pad_num_Z b_num an bn)
    (rat_poly_general_pad_den_Z b_den am bm)
    out_num out_den.

Lemma rat_poly_add_general_spec_R_sem :
  forall a_num a_den b_num b_den out_num out_den an am bn bm,
    rat_poly_add_general_spec_R
      a_num a_den b_num b_den out_num out_den an am bn bm ->
    poly_frac_add_spec_R a_num a_den b_num b_den out_num out_den.
Proof.
  intros a_num a_den b_num b_den out_num out_den an am bn bm H.
  destruct H as [_ [_ Hsem]].
  unfold poly_frac_add_spec_R in *.
  destruct Hsem as [Hnum Hden].
  split; intros x.
  - specialize (Hnum x).
    unfold rat_poly_general_pad_num_Z, rat_poly_general_pad_den_Z in Hnum.
    rewrite !poly_eval_R_poly_pad_Z in Hnum.
    exact Hnum.
  - specialize (Hden x).
    unfold rat_poly_general_pad_num_Z, rat_poly_general_pad_den_Z in Hden.
    rewrite !poly_eval_R_poly_pad_Z in Hden.
    exact Hden.
Qed.

Lemma rat_poly_sub_general_spec_R_sem :
  forall a_num a_den b_num b_den out_num out_den an am bn bm,
    rat_poly_sub_general_spec_R
      a_num a_den b_num b_den out_num out_den an am bn bm ->
    poly_frac_sub_spec_R a_num a_den b_num b_den out_num out_den.
Proof.
  intros a_num a_den b_num b_den out_num out_den an am bn bm H.
  destruct H as [_ [_ Hsem]].
  unfold poly_frac_sub_spec_R in *.
  destruct Hsem as [Hnum Hden].
  split; intros x.
  - specialize (Hnum x).
    unfold rat_poly_general_pad_num_Z, rat_poly_general_pad_den_Z in Hnum.
    rewrite !poly_eval_R_poly_pad_Z in Hnum.
    exact Hnum.
  - specialize (Hden x).
    unfold rat_poly_general_pad_num_Z, rat_poly_general_pad_den_Z in Hden.
    rewrite !poly_eval_R_poly_pad_Z in Hden.
    exact Hden.
Qed.

Lemma rat_poly_mul_general_spec_R_sem :
  forall a_num a_den b_num b_den out_num out_den an am bn bm,
    rat_poly_mul_general_spec_R
      a_num a_den b_num b_den out_num out_den an am bn bm ->
    poly_frac_mul_spec_R a_num a_den b_num b_den out_num out_den.
Proof.
  intros a_num a_den b_num b_den out_num out_den an am bn bm H.
  destruct H as [_ [_ Hsem]].
  unfold poly_frac_mul_spec_R in *.
  destruct Hsem as [Hnum Hden].
  split; intros x.
  - specialize (Hnum x).
    unfold rat_poly_general_pad_num_Z, rat_poly_general_pad_den_Z in Hnum.
    rewrite !poly_eval_R_poly_pad_Z in Hnum.
    exact Hnum.
  - specialize (Hden x).
    unfold rat_poly_general_pad_num_Z, rat_poly_general_pad_den_Z in Hden.
    rewrite !poly_eval_R_poly_pad_Z in Hden.
    exact Hden.
Qed.

Lemma rat_poly_div_general_spec_R_sem :
  forall a_num a_den b_num b_den out_num out_den an am bn bm,
    rat_poly_div_general_spec_R
      a_num a_den b_num b_den out_num out_den an am bn bm ->
    poly_frac_div_spec_R a_num a_den b_num b_den out_num out_den.
Proof.
  intros a_num a_den b_num b_den out_num out_den an am bn bm H.
  destruct H as [_ [_ Hsem]].
  unfold poly_frac_div_spec_R in *.
  destruct Hsem as [Hnum Hden].
  split; intros x.
  - specialize (Hnum x).
    unfold rat_poly_general_pad_num_Z, rat_poly_general_pad_den_Z in Hnum.
    rewrite !poly_eval_R_poly_pad_Z in Hnum.
    exact Hnum.
  - specialize (Hden x).
    unfold rat_poly_general_pad_num_Z, rat_poly_general_pad_den_Z in Hden.
    rewrite !poly_eval_R_poly_pad_Z in Hden.
    exact Hden.
Qed.

Lemma rat_poly_add_general_eval_R :
  forall a_num a_den b_num b_den out_num out_den an am bn bm x,
    rat_poly_add_general_spec_R
      a_num a_den b_num b_den out_num out_den an am bn bm ->
    rat_frac_defined_R a_num a_den x ->
    rat_frac_defined_R b_num b_den x ->
    rat_frac_eval_R out_num out_den x =
      (rat_frac_eval_R a_num a_den x + rat_frac_eval_R b_num b_den x)%R.
Proof.
  intros a_num a_den b_num b_den out_num out_den an am bn bm x Hspec Ha Hb.
  pose proof (rat_poly_add_general_spec_R_sem _ _ _ _ _ _ _ _ _ _ Hspec) as Hsem.
  destruct Hsem as [Hnum Hden].
  unfold rat_frac_defined_R in *.
  unfold rat_frac_eval_R.
  rewrite Hnum, Hden.
  field; split; auto.
Qed.

Lemma rat_poly_sub_general_eval_R :
  forall a_num a_den b_num b_den out_num out_den an am bn bm x,
    rat_poly_sub_general_spec_R
      a_num a_den b_num b_den out_num out_den an am bn bm ->
    rat_frac_defined_R a_num a_den x ->
    rat_frac_defined_R b_num b_den x ->
    rat_frac_eval_R out_num out_den x =
      (rat_frac_eval_R a_num a_den x - rat_frac_eval_R b_num b_den x)%R.
Proof.
  intros a_num a_den b_num b_den out_num out_den an am bn bm x Hspec Ha Hb.
  pose proof (rat_poly_sub_general_spec_R_sem _ _ _ _ _ _ _ _ _ _ Hspec) as Hsem.
  destruct Hsem as [Hnum Hden].
  unfold rat_frac_defined_R in *.
  unfold rat_frac_eval_R.
  rewrite Hnum, Hden.
  field; split; auto.
Qed.

Lemma rat_poly_mul_general_eval_R :
  forall a_num a_den b_num b_den out_num out_den an am bn bm x,
    rat_poly_mul_general_spec_R
      a_num a_den b_num b_den out_num out_den an am bn bm ->
    rat_frac_defined_R a_num a_den x ->
    rat_frac_defined_R b_num b_den x ->
    rat_frac_eval_R out_num out_den x =
      (rat_frac_eval_R a_num a_den x * rat_frac_eval_R b_num b_den x)%R.
Proof.
  intros a_num a_den b_num b_den out_num out_den an am bn bm x Hspec Ha Hb.
  pose proof (rat_poly_mul_general_spec_R_sem _ _ _ _ _ _ _ _ _ _ Hspec) as Hsem.
  destruct Hsem as [Hnum Hden].
  unfold rat_frac_defined_R in *.
  unfold rat_frac_eval_R.
  rewrite Hnum, Hden.
  field; split; auto.
Qed.

Lemma rat_poly_square_general_eval_R :
  forall a_num a_den out_num out_den an am x,
    rat_poly_square_general_spec_R
      a_num a_den out_num out_den an am ->
    rat_frac_defined_R a_num a_den x ->
    rat_frac_eval_R out_num out_den x =
      (rat_frac_eval_R a_num a_den x * rat_frac_eval_R a_num a_den x)%R.
Proof.
  intros a_num a_den out_num out_den an am x Hspec Ha.
  unfold rat_poly_square_general_spec_R in Hspec.
  eapply rat_poly_mul_general_eval_R; eauto.
Qed.

Lemma rat_poly_div_general_eval_R :
  forall a_num a_den b_num b_den out_num out_den an am bn bm x,
    rat_poly_div_general_spec_R
      a_num a_den b_num b_den out_num out_den an am bn bm ->
    rat_frac_defined_R a_num a_den x ->
    rat_frac_defined_R b_num b_den x ->
    poly_eval_R b_num x <> 0%R ->
    rat_frac_eval_R out_num out_den x =
      (rat_frac_eval_R a_num a_den x / rat_frac_eval_R b_num b_den x)%R.
Proof.
  intros a_num a_den b_num b_den out_num out_den an am bn bm x Hspec Ha Hb Hbn.
  pose proof (rat_poly_div_general_spec_R_sem _ _ _ _ _ _ _ _ _ _ Hspec) as Hsem.
  destruct Hsem as [Hnum Hden].
  unfold rat_frac_defined_R in *.
  unfold rat_frac_eval_R.
  rewrite Hnum, Hden.
  field; repeat split; auto.
Qed.

Definition rat_poly_eq_spec_R
  (a_num a_den b_num b_den : list Z) : Prop :=
  forall x,
    (poly_eval_R a_num x * poly_eval_R b_den x =
     poly_eval_R b_num x * poly_eval_R a_den x)%R.

Lemma rat_poly_eq_Z_sem :
  forall a_num a_den b_num b_den,
    1 <= Zlength a_num ->
    1 <= Zlength a_den ->
    1 <= Zlength b_num ->
    1 <= Zlength b_den ->
    rat_poly_eq_Z a_num a_den b_num b_den ->
    rat_poly_eq_spec_R a_num a_den b_num b_den.
Proof.
  intros a_num a_den b_num b_den Ha_num Ha_den Hb_num Hb_den Heq x.
  unfold rat_poly_eq_spec_R.
  unfold rat_poly_eq_Z in Heq.
  pose proof (poly_zero_Z_eval_R_zero
                (poly_frac_sub_num_Z a_num a_den b_num b_den) x Heq)
    as Hzero.
  pose proof (poly_frac_sub_spec_R_intro a_num a_den b_num b_den
                (poly_mul_Z_spec_R_correct a_den b_den Ha_den Hb_den)
                (poly_mul_Z_spec_R_correct a_num b_den Ha_num Hb_den)
                (poly_mul_Z_spec_R_correct b_num a_den Hb_num Ha_den))
    as Hsub.
  destruct Hsub as [Hnum _].
  specialize (Hnum x).
  rewrite Hzero in Hnum.
  lra.
Qed.
