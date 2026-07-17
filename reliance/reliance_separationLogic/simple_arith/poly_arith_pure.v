Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lra.
Require Import Coq.Lists.List.
Require Import Coq.Reals.Reals.
Require Import String.
From AUXLib Require Import int_auto Axioms Feq Idents VMap.
Require Import SetsClass.SetsClass.
Import SetsNotation.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Notation length := List.length.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Fixpoint poly_add_Z (a b : list Z) : list Z :=
  match a, b with
  | x :: xs, y :: ys => (x + y) :: poly_add_Z xs ys
  | _, _ => nil
  end.

Fixpoint poly_sub_Z (a b : list Z) : list Z :=
  match a, b with
  | x :: xs, y :: ys => (x - y) :: poly_sub_Z xs ys
  | _, _ => nil
  end.

Definition poly_result_len (a b : list Z) : Z :=
  Z.max 0 (Zlength a + Zlength b - 1).

Definition pad_to (n : Z) (p : list Z) : list Z :=
  p ++ repeat 0%Z (Z.to_nat (Z.max 0 (n - Zlength p))).

Definition poly_scale (c : Z) (p : list Z) : list Z :=
  map (fun x => c * x) p.

Definition poly_shift (k : Z) (p : list Z) : list Z :=
  repeat 0%Z (Z.to_nat (Z.max 0 k)) ++ p.

Fixpoint poly_add_pad (a b : list Z) : list Z :=
  match a, b with
  | nil, _ => b
  | _, nil => a
  | x :: xs, y :: ys => (x + y) :: poly_add_pad xs ys
  end.

Fixpoint poly_mul_rows_from (offset : Z) (a b : list Z) : list Z :=
  match a with
  | nil => nil
  | x :: xs =>
      poly_add_pad
        (poly_shift offset (poly_scale x b))
        (poly_mul_rows_from (offset + 1) xs b)
  end.

Definition poly_mul_prefix_Z (a b : list Z) (i : Z) : list Z :=
  pad_to (poly_result_len a b)
    (poly_mul_rows_from 0 (firstn (Z.to_nat (Z.max 0 i)) a) b).

Definition poly_mul_cell_prefix_Z (a b : list Z) (i j : Z) : list Z :=
  let ai := Znth i a 0 in
  poly_add_pad
    (poly_mul_prefix_Z a b i)
    (pad_to (poly_result_len a b)
      (poly_shift i (poly_scale ai (firstn (Z.to_nat (Z.max 0 j)) b)))).

Definition poly_mul_Z (a b : list Z) : list Z :=
  poly_mul_prefix_Z a b (Zlength a).

Definition poly_opp_Z (p : list Z) : list Z :=
  map Z.opp p.

Definition poly_sub_pad_Z (a b : list Z) : list Z :=
  poly_add_pad a (poly_opp_Z b).

Definition poly_nonzero_Z (p : list Z) : Prop :=
  exists i, 0 <= i < Zlength p /\ Znth i p 0 <> 0.

Definition poly_zero_Z (p : list Z) : Prop :=
  forall i, 0 <= i < Zlength p -> Znth i p 0 = 0.

Definition poly_frac_add_num_Z
  (a_num a_den b_num b_den : list Z) : list Z :=
  poly_add_pad (poly_mul_Z a_num b_den) (poly_mul_Z b_num a_den).

Definition poly_frac_add_den_Z
  (a_den b_den : list Z) : list Z :=
  poly_mul_Z a_den b_den.

Definition poly_frac_sub_num_Z
  (a_num a_den b_num b_den : list Z) : list Z :=
  poly_sub_pad_Z (poly_mul_Z a_num b_den) (poly_mul_Z b_num a_den).

Definition poly_frac_sub_den_Z
  (a_den b_den : list Z) : list Z :=
  poly_mul_Z a_den b_den.

Definition poly_frac_mul_num_Z
  (a_num b_num : list Z) : list Z :=
  poly_mul_Z a_num b_num.

Definition poly_frac_mul_den_Z
  (a_den b_den : list Z) : list Z :=
  poly_mul_Z a_den b_den.

Definition poly_frac_div_num_Z
  (a_num b_den : list Z) : list Z :=
  poly_mul_Z a_num b_den.

Definition poly_frac_div_den_Z
  (a_den b_num : list Z) : list Z :=
  poly_mul_Z a_den b_num.

Definition rat_poly_eq_Z
  (a_num a_den b_num b_den : list Z) : Prop :=
  poly_zero_Z (poly_frac_sub_num_Z a_num a_den b_num b_den).

Fixpoint poly_eval_R (p : list Z) (x : R) : R :=
  match p with
  | nil => 0%R
  | a :: ps => (IZR a + x * poly_eval_R ps x)%R
  end.

Definition poly_add_spec_R (a b r : list Z) : Prop :=
  forall x : R, poly_eval_R r x = (poly_eval_R a x + poly_eval_R b x)%R.

Definition poly_sub_spec_R (a b r : list Z) : Prop :=
  forall x : R, poly_eval_R r x = (poly_eval_R a x - poly_eval_R b x)%R.

Definition poly_mul_spec_R (a b r : list Z) : Prop :=
  forall x : R, poly_eval_R r x = (poly_eval_R a x * poly_eval_R b x)%R.

Definition poly_frac_add_spec_R
  (a_num a_den b_num b_den r_num r_den : list Z) : Prop :=
  (forall x : R,
      poly_eval_R r_num x =
      (poly_eval_R a_num x * poly_eval_R b_den x +
       poly_eval_R b_num x * poly_eval_R a_den x)%R) /\
  (forall x : R,
      poly_eval_R r_den x =
      (poly_eval_R a_den x * poly_eval_R b_den x)%R).

Definition poly_frac_sub_spec_R
  (a_num a_den b_num b_den r_num r_den : list Z) : Prop :=
  (forall x : R,
      poly_eval_R r_num x =
      (poly_eval_R a_num x * poly_eval_R b_den x -
       poly_eval_R b_num x * poly_eval_R a_den x)%R) /\
  (forall x : R,
      poly_eval_R r_den x =
      (poly_eval_R a_den x * poly_eval_R b_den x)%R).

Definition poly_frac_mul_spec_R
  (a_num a_den b_num b_den r_num r_den : list Z) : Prop :=
  (forall x : R,
      poly_eval_R r_num x =
      (poly_eval_R a_num x * poly_eval_R b_num x)%R) /\
  (forall x : R,
      poly_eval_R r_den x =
      (poly_eval_R a_den x * poly_eval_R b_den x)%R).

Definition poly_frac_div_spec_R
  (a_num a_den b_num b_den r_num r_den : list Z) : Prop :=
  (forall x : R,
      poly_eval_R r_num x =
      (poly_eval_R a_num x * poly_eval_R b_den x)%R) /\
  (forall x : R,
      poly_eval_R r_den x =
      (poly_eval_R a_den x * poly_eval_R b_num x)%R).

Lemma poly_scale_app :
  forall c l1 l2,
    poly_scale c (l1 ++ l2) = poly_scale c l1 ++ poly_scale c l2.
Proof.
  intros c l1 l2.
  unfold poly_scale.
  rewrite map_app.
  reflexivity.
Qed.

Lemma poly_scale_Zlength :
  forall c p,
    Zlength (poly_scale c p) = Zlength p.
Proof.
  intros c p.
  unfold poly_scale.
  repeat rewrite Zlength_correct.
  rewrite length_map.
  reflexivity.
Qed.

Lemma poly_shift_Zlength :
  forall k p,
    0 <= k ->
    Zlength (poly_shift k p) = k + Zlength p.
Proof.
  intros k p Hk.
  unfold poly_shift.
  rewrite Zlength_app.
  rewrite Zlength_correct.
  rewrite repeat_length.
  rewrite Z2Nat.id by lia.
  lia.
Qed.

Lemma poly_add_Z_Zlength :
  forall a b,
    Zlength a = Zlength b ->
    Zlength (poly_add_Z a b) = Zlength a.
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] Hlen; simpl in *.
  - reflexivity.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - rewrite !Zlength_cons in Hlen.
    simpl.
    rewrite !Zlength_cons.
    rewrite IHa by lia.
    reflexivity.
Qed.

Lemma poly_add_Z_Znth :
  forall a b i,
    Zlength a = Zlength b ->
    0 <= i < Zlength a ->
    Znth i (poly_add_Z a b) 0 = Znth i a 0 + Znth i b 0.
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] i Hlen Hi; simpl in *.
  - exfalso.
    rewrite Zlength_nil in Hi.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - destruct (Z.eq_dec i 0) as [-> | Hnz].
    + reflexivity.
    + rewrite !Zlength_cons in Hlen.
      rewrite !Znth_cons by lia.
      rewrite Zlength_cons in Hi.
      assert (Hlen' : Zlength a = Zlength b) by lia.
      assert (0 < i) by lia.
      assert (Hi' : 0 <= i - 1 < Zlength a) by lia.
      apply IHa; assumption.
Qed.

Lemma poly_add_Z_spec_R_correct :
  forall a b,
    Zlength a = Zlength b ->
    poly_add_spec_R a b (poly_add_Z a b).
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] Hlen x; simpl in *.
  - lra.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - rewrite !Zlength_cons in Hlen.
    specialize (IHa b ltac:(lia) x).
    rewrite IHa.
    rewrite plus_IZR.
    nra.
Qed.

Lemma poly_sub_Z_Zlength :
  forall a b,
    Zlength a = Zlength b ->
    Zlength (poly_sub_Z a b) = Zlength a.
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] Hlen; simpl in *.
  - reflexivity.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - rewrite !Zlength_cons in Hlen.
    simpl.
    rewrite !Zlength_cons.
    rewrite IHa by lia.
    reflexivity.
Qed.

Lemma poly_sub_Z_Znth :
  forall a b i,
    Zlength a = Zlength b ->
    0 <= i < Zlength a ->
    Znth i (poly_sub_Z a b) 0 = Znth i a 0 - Znth i b 0.
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] i Hlen Hi; simpl in *.
  - exfalso.
    rewrite Zlength_nil in Hi.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - destruct (Z.eq_dec i 0) as [-> | Hnz].
    + reflexivity.
    + rewrite !Zlength_cons in Hlen.
      rewrite !Znth_cons by lia.
      rewrite Zlength_cons in Hi.
      assert (Hlen' : Zlength a = Zlength b) by lia.
      assert (0 < i) by lia.
      assert (Hi' : 0 <= i - 1 < Zlength a) by lia.
      apply IHa; assumption.
Qed.

Lemma poly_sub_Z_spec_R_correct :
  forall a b,
    Zlength a = Zlength b ->
    poly_sub_spec_R a b (poly_sub_Z a b).
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] Hlen x; simpl in *.
  - lra.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - rewrite !Zlength_cons in Hlen.
    specialize (IHa b ltac:(lia) x).
    rewrite IHa.
    rewrite minus_IZR.
    nra.
Qed.

Lemma zeros_0 :
  zeros 0 = [].
Proof.
  reflexivity.
Qed.

Lemma zeros_snoc :
  forall n,
    0 <= n ->
    zeros (n + 1) = zeros n ++ [0].
Proof.
  intros n Hn.
  unfold zeros.
  rewrite Z2Nat.inj_add by lia.
  rewrite repeat_app.
  simpl.
  reflexivity.
Qed.

Lemma zeros_cons :
  forall n,
    0 < n ->
    zeros n = 0 :: zeros (n - 1).
Proof.
  intros n Hn.
  unfold zeros.
  replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia.
  simpl.
  reflexivity.
Qed.

Lemma zeros_Zlength :
  forall n,
    0 <= n ->
    Zlength (zeros n) = n.
Proof.
  intros n Hn.
  unfold zeros.
  rewrite Zlength_correct.
  rewrite repeat_length.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma pad_to_Zlength :
  forall n p,
    0 <= n ->
    Zlength (pad_to n p) = Z.max n (Zlength p).
Proof.
  intros n p Hn.
  unfold pad_to.
  rewrite Zlength_app.
  repeat rewrite Zlength_correct.
  rewrite repeat_length.
  rewrite Z2Nat.id by lia.
  lia.
Qed.

Lemma pad_to_id :
  forall n p,
    n <= Zlength p ->
    pad_to n p = p.
Proof.
  intros n p Hle.
  unfold pad_to.
  replace (Z.max 0 (n - Zlength p)) with 0 by lia.
  simpl.
  rewrite app_nil_r.
  reflexivity.
Qed.

Lemma pad_to_nil_zeros :
  forall n,
    0 <= n ->
    pad_to n nil = zeros n.
Proof.
  intros n Hn.
  unfold pad_to, zeros.
  rewrite app_nil_l.
  rewrite Zlength_nil.
  replace (Z.to_nat (Z.max 0 (n - 0))) with (Z.to_nat n) by (f_equal; lia).
  reflexivity.
Qed.

Lemma pad_to_zeros :
  forall n k,
    0 <= k <= n ->
    pad_to n (zeros k) = zeros n.
Proof.
  intros n k Hrange.
  unfold pad_to.
  rewrite zeros_Zlength by lia.
  unfold zeros.
  replace (Z.max 0 (n - k)) with (n - k) by lia.
  replace (Z.to_nat n) with (Z.to_nat k + Z.to_nat (n - k))%nat by lia.
  rewrite <- repeat_app.
  reflexivity.
Qed.

Lemma pad_to_Znth :
  forall n p i,
    0 <= i < n ->
    Zlength p <= n ->
    Znth i (pad_to n p) 0 =
    if Z_lt_dec i (Zlength p) then Znth i p 0 else 0.
Proof.
  intros n p i Hi Hlen.
  unfold pad_to.
  destruct (Z_lt_dec i (Zlength p)) as [Hlt | Hge].
  - rewrite app_Znth1 by lia.
    reflexivity.
  - rewrite app_Znth2 by lia.
    rewrite Znth_repeat.
    reflexivity.
Qed.

Lemma poly_add_pad_Zlength :
  forall a b,
    Zlength (poly_add_pad a b) = Z.max (Zlength a) (Zlength b).
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b]; simpl.
  - lia.
  - rewrite Z.max_r by apply Zlength_nonneg.
    reflexivity.
  - rewrite Z.max_l by apply Zlength_nonneg.
    reflexivity.
  - rewrite !Zlength_cons.
    rewrite IHa.
    lia.
Qed.

Lemma poly_add_pad_Znth :
  forall a b i,
    0 <= i < Z.max (Zlength a) (Zlength b) ->
    Znth i (poly_add_pad a b) 0 = Znth i a 0 + Znth i b 0.
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] i Hi; simpl in *.
  - exfalso.
    replace (Z.max 0 0) with 0 in Hi by lia.
    destruct Hi as [H0 Hi].
    eapply Z.lt_irrefl.
    eapply Z.lt_le_trans; eauto.
  - rewrite Z.max_r in Hi by apply Zlength_nonneg.
    destruct (Z.eq_dec i 0) as [-> | Hneq].
    + replace (Znth 0 (@nil Z) 0) with 0 by (unfold Znth; reflexivity).
      ring_simplify.
      reflexivity.
    + unfold Znth at 2.
      destruct (Z.to_nat i); simpl.
      * ring_simplify.
        reflexivity.
      * ring_simplify.
        reflexivity.
  - rewrite Z.max_l in Hi by apply Zlength_nonneg.
    destruct (Z.eq_dec i 0) as [-> | Hneq].
    + replace (Znth 0 (@nil Z) 0) with 0 by (unfold Znth; reflexivity).
      ring_simplify.
      reflexivity.
    + unfold Znth at 3.
      destruct (Z.to_nat i); simpl.
      * ring_simplify.
        reflexivity.
      * ring_simplify.
        reflexivity.
  - destruct (Z.eq_dec i 0) as [-> | Hneq].
    + reflexivity.
    + rewrite !Znth_cons by lia.
      rewrite IHa.
      2: rewrite !Zlength_cons in Hi; lia.
      lia.
Qed.

Lemma poly_add_pad_assoc :
  forall a b c,
    poly_add_pad a (poly_add_pad b c) =
    poly_add_pad (poly_add_pad a b) c.
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] [|c0 c]; simpl; try reflexivity.
  f_equal.
  - lia.
  - apply IHa.
Qed.

Lemma poly_add_pad_eq_poly_add_Z :
  forall a b,
    Zlength a = Zlength b ->
    poly_add_pad a b = poly_add_Z a b.
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] Hlen; simpl in *.
  - reflexivity.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - rewrite !Zlength_cons in Hlen.
    f_equal.
    apply IHa.
    lia.
Qed.

Lemma poly_sub_pad_eq_poly_sub_Z :
  forall a b,
    Zlength a = Zlength b ->
    poly_sub_pad_Z a b = poly_sub_Z a b.
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] Hlen; simpl in *.
  - reflexivity.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - exfalso.
    repeat rewrite Zlength_correct in Hlen.
    simpl in Hlen.
    lia.
  - unfold poly_sub_pad_Z in *.
    simpl.
    rewrite !Zlength_cons in Hlen.
    f_equal.
    apply IHa.
    lia.
Qed.

Lemma poly_add_pad_spec_R :
  forall a b,
    poly_add_spec_R a b (poly_add_pad a b).
Proof.
  intros a.
  induction a as [|a0 a IHa]; intros [|b0 b] x; simpl.
  - lra.
  - lra.
  - lra.
  - specialize (IHa b x).
    rewrite plus_IZR.
    nra.
Qed.

Lemma poly_opp_Z_spec_R :
  forall p x,
    poly_eval_R (poly_opp_Z p) x = (- poly_eval_R p x)%R.
Proof.
  intros p x.
  induction p as [|a p IHp]; simpl.
  - lra.
  - rewrite opp_IZR.
    rewrite IHp.
    nra.
Qed.

Lemma poly_sub_pad_spec_R :
  forall a b,
    poly_sub_spec_R a b (poly_sub_pad_Z a b).
Proof.
  intros a b x.
  unfold poly_sub_spec_R, poly_sub_pad_Z.
  pose proof (poly_add_pad_spec_R a (poly_opp_Z b)) as Hadd.
  unfold poly_add_spec_R in Hadd.
  specialize (Hadd x).
  rewrite Hadd.
  rewrite (poly_opp_Z_spec_R b x).
  nra.
Qed.

Lemma poly_add_pad_zero_r :
  forall p,
    poly_add_pad p (zeros (Zlength p)) = p.
Proof.
  intros p.
  apply (proj2 (list_eq_ext _ _ 0)).
  split.
  - rewrite poly_add_pad_Zlength.
    rewrite zeros_Zlength by apply Zlength_nonneg.
    lia.
  - intros i Hi.
    rewrite poly_add_pad_Zlength in Hi.
    rewrite poly_add_pad_Znth by exact Hi.
    rewrite zeros_Zlength in Hi by apply Zlength_nonneg.
    unfold zeros.
    rewrite Znth_repeat.
    ring_simplify.
    reflexivity.
Qed.

Lemma poly_result_len_exact :
  forall a b,
    1 <= Zlength a ->
    1 <= Zlength b ->
    poly_result_len a b = Zlength a + Zlength b - 1.
Proof.
  intros a b Ha Hb.
  unfold poly_result_len.
  rewrite Z.max_r by lia.
  reflexivity.
Qed.

Lemma poly_mul_rows_from_bound :
  forall offset a b,
    0 <= offset ->
    1 <= Zlength b ->
    Zlength (poly_mul_rows_from offset a b) <=
    offset + Zlength a + Zlength b - 1.
Proof.
  intros offset a.
  revert offset.
  induction a as [|x xs IH]; intros offset b Hoff Hb; simpl.
  - rewrite Zlength_nil. lia.
  - rewrite poly_add_pad_Zlength.
    assert (Hshift :
      Zlength (poly_shift offset (poly_scale x b)) = offset + Zlength b).
    { rewrite poly_shift_Zlength by lia. rewrite poly_scale_Zlength. lia. }
    assert (Hrec :
      Zlength (poly_mul_rows_from (offset + 1) xs b) <=
      offset + Zlength xs + Zlength b).
    {
      pose proof (IH (offset + 1) b ltac:(lia) Hb) as H.
      replace (offset + Zlength xs + Zlength b)
        with ((offset + 1) + Zlength xs + Zlength b - 1) by lia.
      exact H.
    }
    rewrite Hshift.
    rewrite Zlength_cons.
    eapply Z.le_trans with (m := offset + Zlength xs + Zlength b).
    2: lia.
    apply Z.max_case.
    + pose proof (Zlength_nonneg xs).
      lia.
    + exact Hrec.
Qed.

Lemma poly_mul_prefix_Zlength :
  forall a b i,
    1 <= Zlength a ->
    1 <= Zlength b ->
    0 <= i <= Zlength a ->
    Zlength (poly_mul_prefix_Z a b i) = poly_result_len a b.
Proof.
  intros a b i Ha Hb Hi.
  unfold poly_mul_prefix_Z.
  rewrite Z.max_r by lia.
  rewrite pad_to_Zlength.
  2: rewrite poly_result_len_exact by assumption; lia.
  rewrite poly_result_len_exact by assumption.
  assert (Hfirst :
    Zlength (firstn (Z.to_nat i) a) = i).
  {
    rewrite Zlength_correct.
    rewrite length_firstn.
    rewrite Nat.min_l.
    - rewrite Z2Nat.id by lia.
      reflexivity.
    - rewrite Zlength_correct in Hi.
      lia.
  }
  assert (Hbound :
    Zlength (poly_mul_rows_from 0 (firstn (Z.to_nat i) a) b) <=
    Zlength a + Zlength b - 1).
  {
    pose proof
      (poly_mul_rows_from_bound 0 (firstn (Z.to_nat i) a) b ltac:(lia) Hb) as H.
    rewrite Hfirst in H.
    lia.
  }
  lia.
Qed.

Lemma poly_mul_prefix_zero :
  forall a b,
    1 <= Zlength a ->
    1 <= Zlength b ->
    poly_mul_prefix_Z a b 0 = zeros (poly_result_len a b).
Proof.
  intros a b Ha Hb.
  unfold poly_mul_prefix_Z.
  rewrite Z.max_r by lia.
  simpl.
  apply pad_to_nil_zeros.
  rewrite poly_result_len_exact by assumption.
  lia.
Qed.

Lemma replace_Znth_Zlength :
  forall {A} (i : Z) (v : A) l,
    Zlength (replace_Znth i v l) = Zlength l.
Proof.
  intros.
  apply Zlength_replace_Znth.
Qed.

Lemma firstn_Zlength_exact :
  forall {A} (l : list A) n,
    0 <= n <= Zlength l ->
    Zlength (firstn (Z.to_nat n) l) = n.
Proof.
  intros A l n Hn.
  rewrite Zlength_correct.
  rewrite length_firstn.
  rewrite Nat.min_l.
  - rewrite Z2Nat.id by lia.
    reflexivity.
  - rewrite Zlength_correct in Hn.
    lia.
Qed.

Lemma firstn_Zlength_self :
  forall {A} (l : list A),
    firstn (Z.to_nat (Zlength l)) l = l.
Proof.
  intros A l.
  replace (Z.to_nat (Zlength l)) with (length l).
  2: { rewrite Zlength_correct. lia. }
  rewrite firstn_all2.
  2: lia.
  reflexivity.
Qed.

Lemma firstn_succ_Znth :
  forall l j,
    0 <= j < Zlength l ->
    firstn (Z.to_nat (j + 1)) l = firstn (Z.to_nat j) l ++ [Znth j l 0].
Proof.
  intros l j Hj.
  rewrite Zlength_correct in Hj.
  set (n := Z.to_nat j).
  replace (Z.to_nat (j + 1)) with (S n) by (subst n; lia).
  rewrite (list_split_nth Z n l 0) at 1 by (subst n; lia).
  rewrite firstn_app.
  assert (Hlen : length (firstn n l) = n).
  { subst n. rewrite length_firstn. lia. }
  rewrite firstn_all2 by (rewrite Hlen; lia).
  replace (S n - length (firstn n l))%nat with 1%nat by (rewrite Hlen; lia).
  simpl.
  subst n.
  unfold Znth.
  reflexivity.
Qed.

Lemma poly_shift_app :
  forall k p q,
    poly_shift k (p ++ q) = poly_shift k p ++ q.
Proof.
  intros k p q.
  unfold poly_shift.
  rewrite app_assoc.
  reflexivity.
Qed.

Lemma poly_add_pad_pad_to :
  forall n a b,
    0 <= n ->
    Zlength a <= n ->
    Zlength b <= n ->
    poly_add_pad (pad_to n a) (pad_to n b) = pad_to n (poly_add_pad a b).
Proof.
  intros n a b Hn Ha Hb.
  apply (proj2 (list_eq_ext _ _ 0)).
  split.
  - rewrite poly_add_pad_Zlength.
    rewrite !pad_to_Zlength by lia.
    rewrite poly_add_pad_Zlength.
    lia.
  - intros i Hi.
    rewrite poly_add_pad_Zlength in Hi.
    rewrite !pad_to_Zlength in Hi by lia.
    destruct (Z_lt_dec i (Z.max (Zlength a) (Zlength b))) as [Hlt | Hge].
    + rewrite (poly_add_pad_Znth (pad_to n a) (pad_to n b) i).
      2: {
        rewrite !pad_to_Zlength by lia.
        lia.
      }
      assert (Hin : 0 <= i < n) by lia.
      assert (Hsum_len : Zlength (poly_add_pad a b) <= n).
      {
        rewrite poly_add_pad_Zlength.
        lia.
      }
      rewrite (pad_to_Znth n a i Hin Ha).
      rewrite (pad_to_Znth n b i Hin Hb).
      rewrite (pad_to_Znth n (poly_add_pad a b) i Hin Hsum_len).
      rewrite poly_add_pad_Zlength.
      destruct (Z_lt_dec i (Z.max (Zlength a) (Zlength b))) as [Hres | Hres].
      2: lia.
      rewrite (poly_add_pad_Znth a b i) by lia.
      destruct (Z_lt_dec i (Zlength a)) as [Hia | Hia];
      destruct (Z_lt_dec i (Zlength b)) as [Hib | Hib].
      * reflexivity.
      * assert (Hov_b : (length b <= Z.to_nat i)%nat).
        {
          apply Nat2Z.inj_le.
          rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct.
          lia.
        }
        unfold Znth.
        assert (Hnth_b : nth (Z.to_nat i) b 0 = 0).
        { apply nth_overflow. exact Hov_b. }
        rewrite Hnth_b.
        ring.
      * assert (Hov_a : (length a <= Z.to_nat i)%nat).
        {
          apply Nat2Z.inj_le.
          rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct.
          lia.
        }
        unfold Znth.
        assert (Hnth_a : nth (Z.to_nat i) a 0 = 0).
        { apply nth_overflow. exact Hov_a. }
        rewrite Hnth_a.
        ring.
      * lia.
    + assert (Hin : 0 <= i < n) by lia.
      assert (Hsum_len : Zlength (poly_add_pad a b) <= n).
      {
        rewrite poly_add_pad_Zlength.
        lia.
      }
      rewrite (poly_add_pad_Znth (pad_to n a) (pad_to n b) i).
      2: {
        rewrite !pad_to_Zlength by lia.
        lia.
      }
      rewrite (pad_to_Znth n (poly_add_pad a b) i Hin Hsum_len).
      rewrite (pad_to_Znth n a i Hin Ha).
      rewrite (pad_to_Znth n b i Hin Hb).
      rewrite poly_add_pad_Zlength.
      destruct (Z_lt_dec i (Z.max (Zlength a) (Zlength b))) as [Hres | Hres].
      2: destruct (Z_lt_dec i (Zlength a)) as [Hia | Hia];
         destruct (Z_lt_dec i (Zlength b)) as [Hib | Hib];
         try lia; ring_simplify; reflexivity.
      lia.
Qed.

Lemma poly_mul_rows_from_snoc :
  forall offset a b x,
    0 <= offset ->
    poly_mul_rows_from offset (a ++ [x]) b =
    poly_add_pad (poly_mul_rows_from offset a b)
                 (poly_shift (offset + Zlength a) (poly_scale x b)).
Proof.
  intros offset a.
  revert offset.
  induction a as [|a0 a IHa]; intros offset b x Hoff; simpl.
  - rewrite Zlength_nil.
    replace (offset + 0) with offset by lia.
    destruct (poly_shift offset (poly_scale x b)); reflexivity.
  - rewrite (IHa (offset + 1) b x) by lia.
    rewrite Zlength_cons.
    rewrite poly_add_pad_assoc.
    replace (offset + Z.succ (Zlength a)) with (offset + 1 + Zlength a) by lia.
    reflexivity.
Qed.

Lemma pad_to_snoc_replace :
  forall n l x,
    0 <= n ->
    0 <= Zlength l < n ->
    pad_to n (l ++ [x]) = replace_Znth (Zlength l) x (pad_to n l).
Proof.
  intros n l x Hn Hl.
  apply (proj2 (list_eq_ext _ _ 0)).
  split.
  - rewrite replace_Znth_Zlength.
    rewrite !pad_to_Zlength by lia.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - intros i Hi.
    assert (Hpad_len : Zlength (pad_to n (l ++ [x])) = n).
    {
      rewrite pad_to_Zlength by lia.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite Z.max_l by lia.
      reflexivity.
    }
    rewrite Hpad_len in Hi.
    assert (Hlapp_len : Zlength (l ++ [x]) <= n).
    {
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    }
    assert (Hl_len : Zlength l <= n) by lia.
    destruct (Z_lt_ge_dec i (Zlength l)) as [Hlt | Hge].
    + rewrite (pad_to_Znth n (l ++ [x]) i Hi Hlapp_len).
      rewrite app_Znth1 by lia.
      assert (Hmod_range : 0 <= Zlength l < Zlength (pad_to n l)).
      {
        rewrite pad_to_Zlength by lia.
        lia.
      }
      assert (Hobs_range : 0 <= i < Zlength (pad_to n l)).
      {
        rewrite pad_to_Zlength by lia.
        lia.
      }
      assert (Hneq_li : Zlength l <> i) by lia.
      rewrite (Znth_replace_Znth_Diff 0 (pad_to n l) (Zlength l) i x Hmod_range Hobs_range Hneq_li).
      rewrite (pad_to_Znth n l i Hi Hl_len).
      destruct (Z_lt_dec i (Zlength (l ++ [x]))) as [Hlti_app | Hnlt_app].
      2: {
        rewrite Zlength_app, Zlength_cons, Zlength_nil in Hnlt_app.
        lia.
      }
      destruct (Z_lt_dec i (Zlength l)); [|lia].
      reflexivity.
    + destruct (Z.eq_dec i (Zlength l)) as [Heq | Hneq].
      * subst i.
        rewrite (pad_to_Znth n (l ++ [x]) (Zlength l) Hi Hlapp_len).
        rewrite app_Znth2 by lia.
        rewrite Z.sub_diag.
        simpl.
        assert (Hmod_range : 0 <= Zlength l < Zlength (pad_to n l)).
        {
          rewrite pad_to_Zlength by lia.
          lia.
        }
        rewrite (Znth_replace_Znth_Same 0 (pad_to n l) (Zlength l) x Hmod_range).
        destruct (Z_lt_dec (Zlength l) (Zlength (l ++ [x]))) as [Hlt_app | Hnlt_app].
        2: {
          rewrite Zlength_app, Zlength_cons, Zlength_nil in Hnlt_app.
          lia.
        }
        simpl.
        reflexivity.
      * assert (Hgt : Zlength l < i) by lia.
        rewrite (pad_to_Znth n (l ++ [x]) i Hi Hlapp_len).
        assert (Hmod_range : 0 <= Zlength l < Zlength (pad_to n l)).
        {
          rewrite pad_to_Zlength by lia.
          lia.
        }
        assert (Hobs_range : 0 <= i < Zlength (pad_to n l)).
        {
          rewrite pad_to_Zlength by lia.
          lia.
        }
        assert (Hneq_li : Zlength l <> i) by lia.
        rewrite (Znth_replace_Znth_Diff 0 (pad_to n l) (Zlength l) i x Hmod_range Hobs_range Hneq_li).
        rewrite (pad_to_Znth n l i Hi Hl_len).
        destruct (Z_lt_dec i (Zlength (l ++ [x]))) as [Hlti_app | Hnlt_app].
        -- rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlti_app.
           lia.
        -- destruct (Z_lt_dec i (Zlength l)); [lia | reflexivity].
Qed.

Lemma poly_mul_cell_prefix_zero :
  forall a b i,
    0 <= i < Zlength a ->
    1 <= Zlength b ->
    poly_mul_cell_prefix_Z a b i 0 = poly_mul_prefix_Z a b i.
Proof.
  intros a b i Hi Hb.
  assert (Ha : 1 <= Zlength a) by lia.
  unfold poly_mul_cell_prefix_Z.
  replace
    (poly_shift i
      (poly_scale (Znth i a 0) (firstn (Z.to_nat (Z.max 0 0)) b)))
    with (zeros i).
  2: {
    simpl.
    unfold poly_shift, poly_scale, zeros.
    replace (Z.max 0 i) with i by lia.
    simpl.
    rewrite app_nil_r.
    reflexivity.
  }
  set (len := poly_result_len a b).
  assert (Hrange : 0 <= i <= len).
  {
    unfold len.
    rewrite poly_result_len_exact by lia.
    lia.
  }
  rewrite pad_to_zeros by exact Hrange.
  assert (Hpref_len : Zlength (poly_mul_prefix_Z a b i) = len).
  {
    unfold len.
    apply poly_mul_prefix_Zlength; lia.
  }
  rewrite <- Hpref_len.
  apply poly_add_pad_zero_r.
Qed.

Lemma poly_add_pad_replace_same_len :
  forall a b k x,
    Zlength a = Zlength b ->
    0 <= k < Zlength b ->
    Znth k b 0 = 0 ->
    poly_add_pad a (replace_Znth k x b) =
    replace_Znth k (Znth k a 0 + x) (poly_add_pad a b).
Proof.
  intros a b k x Hlen Hk Hzero.
  apply (proj2 (list_eq_ext _ _ 0)).
  split.
  - rewrite replace_Znth_Zlength.
    rewrite !poly_add_pad_Zlength.
    rewrite replace_Znth_Zlength.
    rewrite Hlen.
    reflexivity.
  - intros i Hi.
    assert (Hk_sum_range : 0 <= k < Zlength (poly_add_pad a b)).
    {
      rewrite poly_add_pad_Zlength, Hlen.
      lia.
    }
    destruct (Z.eq_dec i k) as [Heq | Hneq].
    + subst i.
      rewrite poly_add_pad_Znth by (rewrite Hlen, replace_Znth_Zlength; lia).
      rewrite (Znth_replace_Znth_Same 0 (poly_add_pad a b) k (Znth k a 0 + x) Hk_sum_range).
      rewrite (Znth_replace_Znth_Same 0 b k x Hk).
      ring.
    + assert (Hk_rep_range : 0 <= k < Zlength (replace_Znth k x b)).
      {
        rewrite replace_Znth_Zlength.
        exact Hk.
      }
      assert (Hi_b : 0 <= i < Zlength b).
      {
        rewrite poly_add_pad_Zlength in Hi.
        rewrite replace_Znth_Zlength in Hi.
        rewrite Hlen in Hi.
        replace (Z.max (Zlength b) (Zlength b)) with (Zlength b) in Hi by lia.
        exact Hi.
      }
      assert (Hi_rep_range : 0 <= i < Zlength (replace_Znth k x b)).
      {
        rewrite replace_Znth_Zlength.
        exact Hi_b.
      }
      assert (Hi_sum_range : 0 <= i < Zlength (poly_add_pad a b)).
      {
        rewrite poly_add_pad_Zlength, Hlen.
        replace (Z.max (Zlength b) (Zlength b)) with (Zlength b) by lia.
        exact Hi_b.
      }
      assert (Hneq_ki : k <> i) by congruence.
      rewrite poly_add_pad_Znth by (rewrite Hlen, replace_Znth_Zlength; lia).
      rewrite (Znth_replace_Znth_Diff 0 b k i x Hk Hi_b Hneq_ki).
      rewrite (Znth_replace_Znth_Diff 0 (poly_add_pad a b) k i (Znth k a 0 + x) Hk_sum_range Hi_sum_range Hneq_ki).
      rewrite poly_add_pad_Znth by (rewrite Hlen; lia).
      reflexivity.
Qed.

Lemma poly_mul_row_pad_step :
  forall a b i j,
    0 <= i < Zlength a ->
    0 <= j < Zlength b ->
    pad_to (poly_result_len a b)
      (poly_shift i (poly_scale (Znth i a 0) (firstn (Z.to_nat (j + 1)) b))) =
    replace_Znth (i + j) ((Znth i a 0) * (Znth j b 0))
      (pad_to (poly_result_len a b)
        (poly_shift i (poly_scale (Znth i a 0) (firstn (Z.to_nat j) b)))).
Proof.
  intros a b i j Hi Hj.
  assert (Ha : 1 <= Zlength a) by lia.
  assert (Hb : 1 <= Zlength b) by lia.
  rewrite firstn_succ_Znth by exact Hj.
  rewrite poly_scale_app.
  simpl.
  rewrite poly_shift_app.
  replace (i + j) with
    (Zlength
      (poly_shift i
        (poly_scale (Znth i a 0) (firstn (Z.to_nat j) b)))).
  2: {
    rewrite poly_shift_Zlength by lia.
    rewrite poly_scale_Zlength.
    rewrite firstn_Zlength_exact by lia.
    lia.
  }
  apply pad_to_snoc_replace.
  - rewrite poly_result_len_exact by lia.
    lia.
  - rewrite poly_shift_Zlength by lia.
    rewrite poly_scale_Zlength.
    rewrite firstn_Zlength_exact by lia.
    rewrite poly_result_len_exact by lia.
    lia.
Qed.

Lemma poly_mul_cell_prefix_step :
  forall a b i j,
    0 <= i < Zlength a ->
    0 <= j < Zlength b ->
    poly_mul_cell_prefix_Z a b i (j + 1) =
    replace_Znth (i + j)
      (Znth (i + j) (poly_mul_cell_prefix_Z a b i j) 0 +
       Znth i a 0 * Znth j b 0)
      (poly_mul_cell_prefix_Z a b i j).
Proof.
  intros a b i j Hi Hj.
  assert (Ha : 1 <= Zlength a) by lia.
  assert (Hb : 1 <= Zlength b) by lia.
  set (len := poly_result_len a b).
  set (row_j :=
    pad_to len
      (poly_shift i (poly_scale (Znth i a 0) (firstn (Z.to_nat j) b)))).
  assert (Hpref_len : Zlength (poly_mul_prefix_Z a b i) = len).
  {
    unfold len.
    apply poly_mul_prefix_Zlength; lia.
  }
  assert (Hrow_len : Zlength row_j = len).
  {
    unfold row_j.
    rewrite pad_to_Zlength.
    2: { unfold len. rewrite poly_result_len_exact by lia. lia. }
    unfold len.
    rewrite poly_result_len_exact by lia.
    rewrite poly_shift_Zlength by lia.
    rewrite poly_scale_Zlength.
    rewrite firstn_Zlength_exact by lia.
    lia.
  }
  assert (Hrow_zero : Znth (i + j) row_j 0 = 0).
  {
    unfold row_j.
    assert (Hidx : 0 <= i + j < len).
    {
      unfold len.
      rewrite poly_result_len_exact by lia.
      lia.
    }
    assert (Hbase_len :
      Zlength
        (poly_shift i
          (poly_scale (Znth i a 0) (firstn (Z.to_nat j) b))) <= len).
    {
      unfold len.
      rewrite poly_result_len_exact by lia.
      rewrite poly_shift_Zlength by lia.
      rewrite poly_scale_Zlength.
      rewrite firstn_Zlength_exact by lia.
      lia.
    }
    rewrite (pad_to_Znth len
      (poly_shift i
        (poly_scale (Znth i a 0) (firstn (Z.to_nat j) b)))
      (i + j) Hidx Hbase_len).
    rewrite poly_shift_Zlength by lia.
    rewrite poly_scale_Zlength.
    rewrite firstn_Zlength_exact by lia.
    destruct (Z_lt_dec (i + j) (i + j)); [lia | reflexivity].
  }
  unfold poly_mul_cell_prefix_Z at 1 2 3.
  unfold len in *.
  replace (Z.max 0 (j + 1)) with (j + 1) by lia.
  replace (Z.max 0 j) with j by lia.
  rewrite (poly_mul_row_pad_step a b i j Hi Hj).
  fold row_j.
  assert (Hcell_range : 0 <= i + j < poly_result_len a b).
  {
    rewrite poly_result_len_exact by lia.
    lia.
  }
  replace
    (Znth (i + j)
      (poly_add_pad (poly_mul_prefix_Z a b i) row_j) 0 +
     Znth i a 0 * Znth j b 0)
    with
    (Znth (i + j) (poly_mul_prefix_Z a b i) 0 +
     Znth i a 0 * Znth j b 0).
  2: {
    rewrite (poly_add_pad_Znth (poly_mul_prefix_Z a b i) row_j (i + j)).
    2: {
      rewrite Hpref_len, Hrow_len.
      replace
        (Z.max (poly_result_len a b) (poly_result_len a b))
        with (poly_result_len a b) by lia.
      exact Hcell_range.
    }
    rewrite Hrow_zero.
    ring.
  }
  apply (poly_add_pad_replace_same_len
    (poly_mul_prefix_Z a b i) row_j (i + j) (Znth i a 0 * Znth j b 0)).
  - rewrite Hpref_len, Hrow_len.
    reflexivity.
  - rewrite Hrow_len.
    unfold len.
    rewrite poly_result_len_exact by lia.
    lia.
  - exact Hrow_zero.
Qed.

Lemma poly_mul_cell_prefix_complete :
  forall a b i,
    0 <= i < Zlength a ->
    1 <= Zlength b ->
    poly_mul_cell_prefix_Z a b i (Zlength b) =
    poly_mul_prefix_Z a b (i + 1).
Proof.
  intros a b i Hi Hb.
  assert (Ha : 1 <= Zlength a) by lia.
  set (len := poly_result_len a b).
  unfold poly_mul_cell_prefix_Z, poly_mul_prefix_Z.
  replace (Z.max 0 (Zlength b)) with (Zlength b) by lia.
  replace (Z.max 0 i) with i by lia.
  rewrite firstn_Zlength_self.
  replace (Z.max 0 (i + 1)) with (i + 1) by lia.
  rewrite firstn_succ_Znth by exact Hi.
  rewrite poly_mul_rows_from_snoc by lia.
  replace (0 + Zlength (firstn (Z.to_nat i) a)) with i.
  2: {
    rewrite firstn_Zlength_exact by lia.
    lia.
  }
  apply poly_add_pad_pad_to.
  - unfold len.
    rewrite poly_result_len_exact by lia.
    lia.
  - pose proof (poly_mul_rows_from_bound 0 (firstn (Z.to_nat i) a) b ltac:(lia) Hb) as H.
    rewrite firstn_Zlength_exact in H by lia.
    unfold len.
    rewrite poly_result_len_exact by lia.
    lia.
  - unfold len.
    rewrite poly_result_len_exact by lia.
    rewrite poly_shift_Zlength by lia.
    rewrite poly_scale_Zlength.
    lia.
Qed.

Lemma poly_eval_R_repeat_zero :
  forall n x,
    poly_eval_R (repeat 0%Z n) x = 0%R.
Proof.
  induction n; intros x; simpl.
  - reflexivity.
  - rewrite IHn.
    lra.
Qed.

Lemma poly_eval_R_app_repeat_zero :
  forall p n x,
    poly_eval_R (p ++ repeat 0%Z n) x = poly_eval_R p x.
Proof.
  intros p.
  induction p as [|a p IHp]; intros n x; simpl.
  - apply poly_eval_R_repeat_zero.
  - rewrite IHp.
    lra.
Qed.

Lemma poly_eval_R_pad_to :
  forall n p x,
    poly_eval_R (pad_to n p) x = poly_eval_R p x.
Proof.
  intros n p x.
  unfold pad_to.
  apply poly_eval_R_app_repeat_zero.
Qed.

Lemma poly_eval_R_scale :
  forall c p x,
    poly_eval_R (poly_scale c p) x = (IZR c * poly_eval_R p x)%R.
Proof.
  intros c p x.
  induction p as [|a p IHp]; simpl.
  - lra.
  - rewrite mult_IZR.
    rewrite IHp.
    nra.
Qed.

Lemma poly_eval_R_shift_prefix_zero :
  forall n p x,
    poly_eval_R (repeat 0%Z n ++ p) x = (x ^ n * poly_eval_R p x)%R.
Proof.
  induction n; intros p x; simpl.
  - ring.
  - rewrite IHn.
    simpl.
    ring.
Qed.

Lemma poly_eval_R_shift :
  forall k p x,
    0 <= k ->
    poly_eval_R (poly_shift k p) x = (x ^ Z.to_nat k * poly_eval_R p x)%R.
Proof.
  intros k p x Hk.
  unfold poly_shift.
  replace (Z.max 0 k) with k by lia.
  apply poly_eval_R_shift_prefix_zero.
Qed.

Lemma poly_eval_R_mul_rows_from :
  forall offset a b x,
    0 <= offset ->
    poly_eval_R (poly_mul_rows_from offset a b) x =
    (x ^ Z.to_nat offset * poly_eval_R a x * poly_eval_R b x)%R.
Proof.
  intros offset a.
  revert offset.
  induction a as [|a0 a IHa]; intros offset b x Hoff; simpl.
  - ring.
  - pose proof
      (poly_add_pad_spec_R
         (poly_shift offset (poly_scale a0 b))
         (poly_mul_rows_from (offset + 1) a b)) as Hadd.
    unfold poly_add_spec_R in Hadd.
    specialize (Hadd x).
    rewrite Hadd.
    rewrite poly_eval_R_shift by lia.
    rewrite poly_eval_R_scale.
    rewrite IHa by lia.
    replace (Z.to_nat (offset + 1)) with (S (Z.to_nat offset)) by lia.
    simpl.
    ring.
Qed.

Lemma poly_mul_Z_spec_R_correct :
  forall a b,
    1 <= Zlength a ->
    1 <= Zlength b ->
    poly_mul_spec_R a b (poly_mul_Z a b).
Proof.
  intros a b Ha Hb x.
  unfold poly_mul_Z, poly_mul_prefix_Z.
  replace (Z.max 0 (Zlength a)) with (Zlength a) by lia.
  rewrite firstn_Zlength_self.
  rewrite poly_eval_R_pad_to.
  rewrite poly_eval_R_mul_rows_from by lia.
  simpl.
  ring.
Qed.

Lemma poly_frac_add_spec_R_intro :
  forall a_num a_den b_num b_den,
    poly_mul_spec_R a_den b_den (poly_mul_Z a_den b_den) ->
    poly_mul_spec_R a_num b_den (poly_mul_Z a_num b_den) ->
    poly_mul_spec_R b_num a_den (poly_mul_Z b_num a_den) ->
    poly_frac_add_spec_R a_num a_den b_num b_den
      (poly_frac_add_num_Z a_num a_den b_num b_den)
      (poly_frac_add_den_Z a_den b_den).
Proof.
  intros a_num a_den b_num b_den Hden Hlhs Hrhs.
  split; intro x;
  unfold poly_frac_add_num_Z, poly_frac_add_den_Z.
  - pose proof (poly_add_pad_spec_R (poly_mul_Z a_num b_den) (poly_mul_Z b_num a_den))
      as Hadd.
    unfold poly_add_spec_R in Hadd.
    specialize (Hadd x).
    rewrite Hadd.
    rewrite Hlhs, Hrhs.
    nra.
  - apply Hden.
Qed.

Lemma poly_frac_sub_spec_R_intro :
  forall a_num a_den b_num b_den,
    poly_mul_spec_R a_den b_den (poly_mul_Z a_den b_den) ->
    poly_mul_spec_R a_num b_den (poly_mul_Z a_num b_den) ->
    poly_mul_spec_R b_num a_den (poly_mul_Z b_num a_den) ->
    poly_frac_sub_spec_R a_num a_den b_num b_den
      (poly_frac_sub_num_Z a_num a_den b_num b_den)
      (poly_frac_sub_den_Z a_den b_den).
Proof.
  intros a_num a_den b_num b_den Hden Hlhs Hrhs.
  split; intro x;
  unfold poly_frac_sub_num_Z, poly_frac_sub_den_Z.
  - pose proof (poly_sub_pad_spec_R (poly_mul_Z a_num b_den) (poly_mul_Z b_num a_den))
      as Hsub.
    unfold poly_sub_spec_R in Hsub.
    specialize (Hsub x).
    rewrite Hsub.
    rewrite Hlhs, Hrhs.
    nra.
  - apply Hden.
Qed.

Lemma poly_frac_mul_spec_R_intro :
  forall a_num a_den b_num b_den,
    poly_mul_spec_R a_num b_num (poly_mul_Z a_num b_num) ->
    poly_mul_spec_R a_den b_den (poly_mul_Z a_den b_den) ->
    poly_frac_mul_spec_R a_num a_den b_num b_den
      (poly_frac_mul_num_Z a_num b_num)
      (poly_frac_mul_den_Z a_den b_den).
Proof.
  intros a_num a_den b_num b_den Hnum Hden.
  split; intro x;
  unfold poly_frac_mul_num_Z, poly_frac_mul_den_Z.
  - apply Hnum.
  - apply Hden.
Qed.

Lemma poly_frac_div_spec_R_intro :
  forall a_num a_den b_num b_den,
    poly_mul_spec_R a_num b_den (poly_mul_Z a_num b_den) ->
    poly_mul_spec_R a_den b_num (poly_mul_Z a_den b_num) ->
    poly_frac_div_spec_R a_num a_den b_num b_den
      (poly_frac_div_num_Z a_num b_den)
      (poly_frac_div_den_Z a_den b_num).
Proof.
  intros a_num a_den b_num b_den Hnum Hden.
  split; intro x;
  unfold poly_frac_div_num_Z, poly_frac_div_den_Z.
  - apply Hnum.
  - apply Hden.
Qed.

Definition int_range_Z (z : Z) : Prop :=
  (-2147483648 <= z <= 2147483647)%Z.

Definition poly_coeff_in_int_range_Z (p : list Z) : Prop :=
  forall k, 0 <= k < Zlength p -> int_range_Z (Znth k p 0).

Definition poly_mul_int_safe_Z (a b : list Z) : Prop :=
  poly_coeff_in_int_range_Z (poly_mul_Z a b) /\
  (forall i j,
      0 <= i < Zlength a ->
      0 <= j < Zlength b ->
      int_range_Z (Znth i a 0 * Znth j b 0)) /\
  (forall i j,
      0 <= i < Zlength a ->
      0 <= j < Zlength b ->
      int_range_Z
        (Znth (i + j) (poly_mul_cell_prefix_Z a b i j) 0 +
         Znth i a 0 * Znth j b 0)).

Definition poly_frac_mul_int_safe_Z
  (a_num a_den b_num b_den : list Z) : Prop :=
  poly_mul_int_safe_Z a_num b_num /\
  poly_mul_int_safe_Z a_den b_den.

Definition poly_frac_add_int_safe_Z
  (a_num a_den b_num b_den : list Z) : Prop :=
  poly_mul_int_safe_Z a_num b_den /\
  poly_mul_int_safe_Z b_num a_den /\
  poly_coeff_in_int_range_Z
    (poly_frac_add_num_Z a_num a_den b_num b_den) /\
  poly_mul_int_safe_Z a_den b_den.

Definition poly_frac_sub_int_safe_Z
  (a_num a_den b_num b_den : list Z) : Prop :=
  poly_mul_int_safe_Z a_num b_den /\
  poly_mul_int_safe_Z b_num a_den /\
  poly_coeff_in_int_range_Z
    (poly_frac_sub_num_Z a_num a_den b_num b_den) /\
  poly_mul_int_safe_Z a_den b_den.

Definition poly_frac_div_int_safe_Z
  (a_num a_den b_num b_den : list Z) : Prop :=
  poly_mul_int_safe_Z a_num b_den /\
  poly_mul_int_safe_Z a_den b_num.

Definition rat_poly_wf_Z
  (num den : list Z) (num_deg den_deg : Z) : Prop :=
  Zlength num = num_deg /\
  Zlength den = den_deg /\
  poly_nonzero_Z den.

