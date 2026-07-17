Require Import Coq.ZArith.ZArith.
Require Import Coq.Strings.String.
Require Import Coq.Reals.Reals.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents VMap ListLib.
Require Import SetsClass.SetsClass.
Import SetsNotation.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_model.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_geometry.
Require Export SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib.

Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma line_intersection_det_mul1_call_ready_Z :
  forall la1_num la1_den lb1_num lb1_den lc1_num lc1_den
         la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m,
    line_intersection_dims_ok_Z n m ->
    line_intersection_input_wf_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m ->
    line_intersection_all_int_safe_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den ->
    poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m.
Proof.
  intros until m; intros Hdims Hwf Hsafe.
  unfold line_intersection_dims_ok_Z in Hdims.
  destruct Hdims as [Hn [Hm [H2n [H2m _]]]].
  unfold line_intersection_input_wf_Z in Hwf.
  destruct Hwf as [Hl1 [Hl2 _]].
  unfold rat_line_wf_Z in Hl1, Hl2.
  destruct Hl1 as [HA1 [_ _]].
  destruct Hl2 as [_ [HB2 _]].
  unfold line_intersection_all_int_safe_Z in Hsafe.
  destruct Hsafe as [_ [_ [Hdet _]]].
  unfold line_det_int_safe_Z in Hdet.
  destruct Hdet as [Hmul _].
  unfold poly_frac_mul_call_ready_Z.
  split; [exact Hn|].
  split; [exact Hm|].
  split; [replace (n + n - 1) with (2 * n - 1) by lia; exact H2n|].
  split; [replace (m + m - 1) with (2 * m - 1) by lia; exact H2m|].
  split; [unfold rat_poly_pair_wf_Z; split; assumption| exact Hmul].
Qed.

Lemma line_intersection_det_mul2_call_ready_Z :
  forall la1_num la1_den lb1_num lb1_den lc1_num lc1_den
         la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m,
    line_intersection_dims_ok_Z n m ->
    line_intersection_input_wf_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m ->
    line_intersection_all_int_safe_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den ->
    poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m.
Proof.
  intros until m; intros Hdims Hwf Hsafe.
  unfold line_intersection_dims_ok_Z in Hdims.
  destruct Hdims as [Hn [Hm [H2n [H2m _]]]].
  unfold line_intersection_input_wf_Z in Hwf.
  destruct Hwf as [Hl1 [Hl2 _]].
  unfold rat_line_wf_Z in Hl1, Hl2.
  destruct Hl1 as [_ [HB1 _]].
  destruct Hl2 as [HA2 [_ _]].
  unfold line_intersection_all_int_safe_Z in Hsafe.
  destruct Hsafe as [_ [_ [Hdet _]]].
  unfold line_det_int_safe_Z in Hdet.
  destruct Hdet as [_ [Hmul _]].
  unfold poly_frac_mul_call_ready_Z.
  split; [exact Hn|].
  split; [exact Hm|].
  split; [replace (n + n - 1) with (2 * n - 1) by lia; exact H2n|].
  split; [replace (m + m - 1) with (2 * m - 1) by lia; exact H2m|].
  split; [unfold rat_poly_pair_wf_Z; split; assumption| exact Hmul].
Qed.

Lemma line_intersection_det_sub_call_ready_Z :
  forall la1_num la1_den lb1_num lb1_den lc1_num lc1_den
         la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m,
    line_intersection_dims_ok_Z n m ->
    line_intersection_input_wf_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m ->
    line_intersection_all_int_safe_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den ->
    poly_frac_sub_call_ready_Z
      (poly_frac_mul_num_Z la1_num lb2_num)
      (poly_frac_mul_den_Z la1_den lb2_den)
      (poly_frac_mul_num_Z la2_num lb1_num)
      (poly_frac_mul_den_Z la2_den lb1_den)
      (2 * n - 1) (2 * m - 1).
Proof.
  intros until m; intros Hdims Hwf Hsafe.
  unfold line_intersection_dims_ok_Z in Hdims.
  destruct Hdims as [Hn [Hm [_ [_ [Hsub_num [Hsub_den _]]]]]].
  unfold line_intersection_input_wf_Z in Hwf.
  destruct Hwf as [Hl1 [Hl2 [_ [_ [_ [Hden _]]]]]].
  unfold rat_line_wf_Z in Hl1, Hl2.
  destruct Hl1 as [HA1 [HB1 _]].
  destruct Hl2 as [HA2 [HB2 _]].
  unfold rat_poly_wf_Z in HA1, HB1, HA2, HB2.
  destruct HA1 as [HA1n [HA1d _]].
  destruct HB1 as [HB1n [HB1d _]].
  destruct HA2 as [HA2n [HA2d _]].
  destruct HB2 as [HB2n [HB2d _]].
  unfold line_intersection_den_nonzero_Z in Hden.
  destruct Hden as [_ [_ [_ [_ [Hnz_a1b2 [Hnz_a2b1 _]]]]]].
  unfold line_intersection_all_int_safe_Z in Hsafe.
  destruct Hsafe as [_ [_ [Hdet _]]].
  unfold line_det_int_safe_Z in Hdet.
  destruct Hdet as [_ [_ Hsub]].
  unfold poly_frac_sub_call_ready_Z.
  split; [lia|].
  split; [lia|].
  split.
  - replace (2 * n - 1 + (2 * m - 1) - 1)
      with (2 * n + 2 * m - 3) by lia.
    exact Hsub_num.
  - split.
    + replace (2 * m - 1 + (2 * m - 1) - 1)
      with (4 * m - 3) by lia.
      exact Hsub_den.
    + split.
      * unfold rat_poly_pair_wf_Z; split.
        -- unfold rat_poly_wf_Z; repeat split.
           ++ rewrite poly_frac_mul_num_Zlength by (try rewrite HA1n; try rewrite HB2n; lia).
              rewrite HA1n, HB2n; lia.
           ++ rewrite poly_frac_mul_den_Zlength by (try rewrite HA1d; try rewrite HB2d; lia).
              rewrite HA1d, HB2d; lia.
           ++ exact Hnz_a1b2.
        -- unfold rat_poly_wf_Z; repeat split.
           ++ rewrite poly_frac_mul_num_Zlength by (try rewrite HA2n; try rewrite HB1n; lia).
              rewrite HA2n, HB1n; lia.
           ++ rewrite poly_frac_mul_den_Zlength by (try rewrite HA2d; try rewrite HB1d; lia).
              rewrite HA2d, HB1d; lia.
           ++ exact Hnz_a2b1.
      * exact Hsub.
Qed.

Lemma line_intersection_xdiv_call_ready_Z :
  forall la1_num la1_den lb1_num lb1_den lc1_num lc1_den
         la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m,
    line_intersection_dims_ok_Z n m ->
    line_intersection_input_wf_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m ->
    line_intersection_all_int_safe_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den ->
    poly_frac_div_call_ready_Z
      (line_x_pre_num_Z lb1_num lb1_den lc1_num lc1_den lb2_num lb2_den lc2_num lc2_den)
      (line_x_pre_den_Z lb1_num lb1_den lc1_num lc1_den lb2_num lb2_den lc2_num lc2_den)
      (line_det_num_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den)
      (line_det_den_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den)
      (2 * n + 2 * m - 3) (4 * m - 3).
Proof.
  intros until m; intros Hdims Hwf Hsafe.
  unfold line_intersection_dims_ok_Z in Hdims.
  destruct Hdims as [Hn [Hm [_ [_ [Hsum [H4m Hcap]]]]]].
  unfold line_intersection_input_wf_Z in Hwf.
  destruct Hwf as [_ [_ [_ [_ [_ [Hden [Hxwf [_ Hdetwf]]]]]]]].
  unfold line_intersection_den_nonzero_Z in Hden.
  destruct Hden as [_ [_ [_ [_ [_ [_ [Hxden_nz [_ [Hdet_num_nz Hdet_den_nz]]]]]]]]].
  destruct Hxwf as [Hxnum_len Hxden_len].
  destruct Hdetwf as [Hdetnum_len Hdetden_len].
  unfold line_intersection_all_int_safe_Z in Hsafe.
  destruct Hsafe as [_ [_ [_ [Hxdiv_safe _]]]].
  unfold poly_frac_div_call_ready_Z.
  split; [lia|].
  split; [lia|].
  split.
  - replace (2 * n + 2 * m - 3 + (4 * m - 3) - 1)
      with (2 * n + 6 * m - 7) by lia.
    exact Hcap.
  - split.
    + replace (4 * m - 3 + (2 * n + 2 * m - 3) - 1)
        with (2 * n + 6 * m - 7) by lia.
      exact Hcap.
    + split.
      * unfold rat_poly_pair_wf_Z; split;
          unfold rat_poly_wf_Z; repeat split; try assumption.
      * split; [exact Hdet_num_nz| exact Hxdiv_safe].
Qed.

Lemma line_intersection_ydiv_call_ready_Z :
  forall la1_num la1_den lb1_num lb1_den lc1_num lc1_den
         la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m,
    line_intersection_dims_ok_Z n m ->
    line_intersection_input_wf_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m ->
    line_intersection_all_int_safe_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den ->
    poly_frac_div_call_ready_Z
      (line_y_pre_num_Z la1_num la1_den lc1_num lc1_den la2_num la2_den lc2_num lc2_den)
      (line_y_pre_den_Z la1_num la1_den lc1_num lc1_den la2_num la2_den lc2_num lc2_den)
      (line_det_num_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den)
      (line_det_den_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den)
      (2 * n + 2 * m - 3) (4 * m - 3).
Proof.
  intros until m; intros Hdims Hwf Hsafe.
  unfold line_intersection_dims_ok_Z in Hdims.
  destruct Hdims as [Hn [Hm [_ [_ [Hsum [H4m Hcap]]]]]].
  unfold line_intersection_input_wf_Z in Hwf.
  destruct Hwf as [_ [_ [_ [_ [_ [Hden [_ [Hywf Hdetwf]]]]]]]].
  unfold line_intersection_den_nonzero_Z in Hden.
  destruct Hden as [_ [_ [_ [_ [_ [_ [_ [Hyden_nz [Hdet_num_nz Hdet_den_nz]]]]]]]]].
  destruct Hywf as [Hynum_len Hyden_len].
  destruct Hdetwf as [Hdetnum_len Hdetden_len].
  unfold line_intersection_all_int_safe_Z in Hsafe.
  destruct Hsafe as [_ [_ [_ [_ Hydiv_safe]]]].
  unfold poly_frac_div_call_ready_Z.
  split; [lia|].
  split; [lia|].
  split.
  - replace (2 * n + 2 * m - 3 + (4 * m - 3) - 1)
      with (2 * n + 6 * m - 7) by lia.
    exact Hcap.
  - split.
    + replace (4 * m - 3 + (2 * n + 2 * m - 3) - 1)
        with (2 * n + 6 * m - 7) by lia.
      exact Hcap.
    + split.
      * unfold rat_poly_pair_wf_Z; split;
          unfold rat_poly_wf_Z; repeat split; try assumption.
      * split; [exact Hdet_num_nz| exact Hydiv_safe].
Qed.

Lemma rat_poly_store_Z_to_undef_Z :
  forall p num_ptr den_ptr num_deg den_deg num den,
    rat_poly_store_Z p num_ptr den_ptr num_deg den_deg num den
    |--
    rat_poly_store_undef_Z
      p num_ptr den_ptr num_deg den_deg num_deg den_deg.
Proof.
  intros.
  unfold rat_poly_store_Z, rat_poly_store_undef_Z.
  sep_apply_l_atomic (IntArray.full_to_undef_full num_ptr num_deg num).
  sep_apply_l_atomic (IntArray.full_to_undef_full den_ptr den_deg den).
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma line_intersection_out_x_addr_Z :
  forall ws out out_x,
    out = &((ws) # "rat_line_intersection_workspace" ->ₛ "out") ->
    out_x = &(out # "rat_point" ->ₛ "x") ->
    out_x = &((ws) # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x").
Proof.
  intros.
  subst.
  csimpl.
  reflexivity.
Qed.

Lemma line_intersection_out_y_addr_Z :
  forall ws out out_y,
    out = &((ws) # "rat_line_intersection_workspace" ->ₛ "out") ->
    out_y = &(out # "rat_point" ->ₛ "y") ->
    out_y = &((ws) # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y").
Proof.
  intros.
  subst.
  csimpl.
  reflexivity.
Qed.

Lemma line_intersection_workspace_out_store_Z_pack :
  forall ws x_num_ptr x_den_ptr y_num_ptr y_den_ptr
         x_num_deg x_den_deg y_num_deg y_den_deg
         x_num x_den y_num y_den,
    rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y"))
      y_num_ptr y_den_ptr y_num_deg y_den_deg y_num y_den **
    rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x"))
      x_num_ptr x_den_ptr x_num_deg x_den_deg x_num x_den
    |--
    rat_point_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "out"))
      x_num_ptr x_den_ptr y_num_ptr y_den_ptr
      x_num_deg x_den_deg y_num_deg y_den_deg
      x_num x_den y_num y_den.
Proof.
  intros.
  unfold rat_point_store_Z.
  csimpl.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Lemma line_intersection_workspace_out_store_undef_Z_swap :
  forall ws x_num_ptr x_den_ptr y_num_ptr y_den_ptr
         old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg
         x_num_cap x_den_cap y_num_cap y_den_cap,
    rat_point_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "out"))
      x_num_ptr x_den_ptr y_num_ptr y_den_ptr
      old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg
      x_num_cap x_den_cap y_num_cap y_den_cap
    |--
    rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y"))
      y_num_ptr y_den_ptr old_y_num_deg old_y_den_deg y_num_cap y_den_cap **
    rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x"))
      x_num_ptr x_den_ptr old_x_num_deg old_x_den_deg x_num_cap x_den_cap.
Proof.
  intros.
  unfold rat_point_store_undef_Z.
  csimpl.
  sepcon_assoc_change.
  repeat cancel.
Qed.

Definition poly_frac_sub_call_frame_Z
  (out tmp1 tmp2 a b : addr)
  (out_num out_den a_num a_den b_num b_den : addr)
  (old_out_num_deg old_out_den_deg n m : Z)
  (la_num la_den lb_num lb_den : list Z) : Assertion :=
  rat_poly_store_undef_Z
    out out_num out_den
    old_out_num_deg old_out_den_deg
    (n + m - 1) (m + m - 1) **
  rat_poly_store_Z a a_num a_den n m la_num la_den **
  rat_poly_store_Z b b_num b_den n m lb_num lb_den **
  IntArray.undef_full tmp1 (n + m - 1) **
  IntArray.undef_full tmp2 (n + m - 1).

Definition poly_frac_div_call_frame_Z
  (out a b : addr)
  (out_num out_den a_num a_den b_num b_den : addr)
  (old_out_num_deg old_out_den_deg n m : Z)
  (la_num la_den lb_num lb_den : list Z) : Assertion :=
  rat_poly_store_undef_Z
    out out_num out_den
    old_out_num_deg old_out_den_deg
    (n + m - 1) (m + n - 1) **
  rat_poly_store_Z a a_num a_den n m la_num la_den **
  rat_poly_store_Z b b_num b_den n m lb_num lb_den.

Definition line_intersection_common_ctx_Z
  (ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det
   sub_tmp1 sub_tmp2 out_x out_y l1 l2
   l1_A l1_B l1_C l2_A l2_B l2_C : addr)
  (n m : Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Prop :=
  ws = ws_pre /\
  l1 = l1_pre /\
  l2 = l2_pre /\
  out = &(ws # "rat_line_intersection_workspace" ->ₛ "out") /\
  tmp_mul1 = &(ws # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") /\
  tmp_mul2 = &(ws # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") /\
  tmp_x_pre = &(ws # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") /\
  tmp_y_pre = &(ws # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") /\
  tmp_det = &(ws # "rat_line_intersection_workspace" ->ₛ "tmp_det") /\
  out_x = &(out # "rat_point" ->ₛ "x") /\
  out_y = &(out # "rat_point" ->ₛ "y") /\
  l1_A = &(l1 # "rat_line" ->ₛ "A") /\
  l1_B = &(l1 # "rat_line" ->ₛ "B") /\
  l1_C = &(l1 # "rat_line" ->ₛ "C") /\
  l2_A = &(l2 # "rat_line" ->ₛ "A") /\
  l2_B = &(l2 # "rat_line" ->ₛ "B") /\
  l2_C = &(l2 # "rat_line" ->ₛ "C") /\
  tmp_mul1 <> 0 /\
  tmp_mul2 <> 0 /\
  tmp_x_pre <> 0 /\
  tmp_y_pre <> 0 /\
  tmp_det <> 0 /\
  sub_tmp1 <> 0 /\
  sub_tmp2 <> 0 /\
  out_x <> 0 /\
  out_y <> 0 /\
  l1_A <> 0 /\
  l1_B <> 0 /\
  l1_C <> 0 /\
  l2_A <> 0 /\
  l2_B <> 0 /\
  l2_C <> 0 /\
  line_intersection_dims_ok_Z n m /\
  line_intersection_input_wf_Z
    la1_num la1_den lb1_num lb1_den lc1_num lc1_den
    la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m /\
  line_intersection_all_int_safe_Z
    la1_num la1_den lb1_num lb1_den lc1_num lc1_den
    la2_num la2_den lb2_num lb2_den lc2_num lc2_den.

Definition line_intersection_init_frame_Z
  (ws l1 l2 : addr)
  (out_x_num out_x_den out_y_num out_y_den : addr)
  (tmp_x_pre_num tmp_x_pre_den
   tmp_y_pre_num tmp_y_pre_den
   tmp_det_num tmp_det_den : addr)
  (sub_tmp1 sub_tmp2 : addr)
  (old_out_x_num_deg old_out_x_den_deg
   old_out_y_num_deg old_out_y_den_deg
   old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg
   old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
   old_tmp_det_num_deg old_tmp_det_den_deg : Z)
  (a1_num a1_den b1_num b1_den c1_num c1_den : addr)
  (a2_num a2_den b2_num b2_den c2_num c2_den : addr)
  (n m : Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Assertion :=
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y"))
    out_y_num out_y_den
    old_out_y_num_deg old_out_y_den_deg
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x"))
    out_x_num out_x_den
    old_out_x_num_deg old_out_x_den_deg
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))
    tmp_x_pre_num tmp_x_pre_den
    old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg
    (2 * n + 2 * m - 3) (4 * m - 3) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))
    tmp_y_pre_num tmp_y_pre_den
    old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
    (2 * n + 2 * m - 3) (4 * m - 3) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_det"))
    tmp_det_num tmp_det_den
    old_tmp_det_num_deg old_tmp_det_den_deg
    ((2 * n - 1) + (2 * m - 1) - 1)
    ((2 * m - 1) + (2 * m - 1) - 1) **
  IntArray.undef_full sub_tmp1 (2 * n + 2 * m - 3) **
  IntArray.undef_full sub_tmp2 (2 * n + 2 * m - 3).

Definition line_intersection_xpre_frame_Z
  (ws l1 l2 : addr)
  (out_x_num out_x_den out_y_num out_y_den : addr)
  (tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den : addr)
  (sub_tmp1 sub_tmp2 : addr)
  (old_out_x_num_deg old_out_x_den_deg
   old_out_y_num_deg old_out_y_den_deg
   old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
   old_tmp_det_num_deg old_tmp_det_den_deg : Z)
  (a1_num a1_den b1_num b1_den c1_num c1_den : addr)
  (a2_num a2_den b2_num b2_den c2_num c2_den : addr)
  (n m : Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Assertion :=
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y"))
    out_y_num out_y_den
    old_out_y_num_deg old_out_y_den_deg
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x"))
    out_x_num out_x_den
    old_out_x_num_deg old_out_x_den_deg
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))
    tmp_y_pre_num tmp_y_pre_den
    old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
    (2 * n + 2 * m - 3) (4 * m - 3) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_det"))
    tmp_det_num tmp_det_den
    old_tmp_det_num_deg old_tmp_det_den_deg
    (2 * n + 2 * m - 3) (4 * m - 3).

Definition line_intersection_xpre_rest_frame_Z
  (ws l1 l2 : addr)
  (out_x_num out_x_den out_y_num out_y_den : addr)
  (tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den : addr)
  (sub_tmp1 sub_tmp2 : addr)
  (old_out_x_num_deg old_out_x_den_deg
   old_out_y_num_deg old_out_y_den_deg
   old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
   old_tmp_det_num_deg old_tmp_det_den_deg : Z)
  (a1_num a1_den b1_num b1_den c1_num c1_den : addr)
  (a2_num a2_den b2_num b2_den c2_num c2_den : addr)
  (n m : Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Assertion :=
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y"))
    out_y_num out_y_den
    old_out_y_num_deg old_out_y_den_deg
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x"))
    out_x_num out_x_den
    old_out_x_num_deg old_out_x_den_deg
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_det"))
    tmp_det_num tmp_det_den
    old_tmp_det_num_deg old_tmp_det_den_deg
    (2 * n + 2 * m - 3) (4 * m - 3).

Definition line_intersection_ypre_frame_Z
  (ws : addr)
  (out_x_num out_x_den out_y_num out_y_den : addr)
  (tmp_x_pre_num tmp_x_pre_den
   tmp_y_pre_num tmp_y_pre_den
   tmp_det_num tmp_det_den : addr)
  (old_out_x_num_deg old_out_x_den_deg
   old_out_y_num_deg old_out_y_den_deg
   old_tmp_det_num_deg old_tmp_det_den_deg : Z)
  (n m : Z)
  (x_num x_den y_num y_den : list Z) : Assertion :=
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y"))
    out_y_num out_y_den
    old_out_y_num_deg old_out_y_den_deg
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x"))
    out_x_num out_x_den
    old_out_x_num_deg old_out_x_den_deg
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7) **
  rat_poly_store_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))
    tmp_x_pre_num tmp_x_pre_den
    (2 * n + 2 * m - 3) (4 * m - 3)
    x_num x_den **
  rat_poly_store_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))
    tmp_y_pre_num tmp_y_pre_den
    (2 * n + 2 * m - 3) (4 * m - 3)
    y_num y_den.

Definition line_intersection_before_xdiv_Z
  (ws l1 l2 : addr)
  (out_x_num out_x_den out_y_num out_y_den : addr)
  (tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den
   tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den
   tmp_det_num tmp_det_den : addr)
  (sub_tmp1 sub_tmp2 : addr)
  (old_out_x_num_deg old_out_x_den_deg
   old_out_y_num_deg old_out_y_den_deg : Z)
  (a1_num a1_den b1_num b1_den c1_num c1_den : addr)
  (a2_num a2_den b2_num b2_den c2_num c2_den : addr)
  (n m : Z)
  (x_pre_num x_pre_den y_pre_num y_pre_den det_num det_den : list Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Assertion :=
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y"))
    out_y_num out_y_den
    old_out_y_num_deg old_out_y_den_deg
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))
    tmp_mul1_num tmp_mul1_den
    (n + n - 1) (m + m - 1)
    (n + n - 1) (m + m - 1) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))
    tmp_mul2_num tmp_mul2_den
    (n + n - 1) (m + m - 1)
    (n + n - 1) (m + m - 1) **
  IntArray.undef_full sub_tmp1 (2 * n + 2 * m - 3) **
  IntArray.undef_full sub_tmp2 (2 * n + 2 * m - 3) **
  rat_poly_store_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))
    tmp_y_pre_num tmp_y_pre_den
    (2 * n + 2 * m - 3) (4 * m - 3)
    y_pre_num y_pre_den **
  rat_line_store_Z
    l1 a1_num a1_den b1_num b1_den c1_num c1_den
    n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den **
  rat_line_store_Z
    l2 a2_num a2_den b2_num b2_den c2_num c2_den
    n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den.

Definition line_intersection_before_ydiv_Z
  (ws l1 l2 : addr)
  (out_x_num out_x_den out_y_num out_y_den : addr)
  (tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den
   tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den
   tmp_det_num tmp_det_den : addr)
  (sub_tmp1 sub_tmp2 : addr)
  (old_out_y_num_deg old_out_y_den_deg : Z)
  (a1_num a1_den b1_num b1_den c1_num c1_den : addr)
  (a2_num a2_den b2_num b2_den c2_num c2_den : addr)
  (n m : Z)
  (y_pre_num y_pre_den det_num det_den x_num x_den : list Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Assertion :=
  rat_poly_store_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x"))
    out_x_num out_x_den
    (2 * n + 6 * m - 7) (2 * n + 6 * m - 7)
    x_num x_den **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))
    tmp_x_pre_num tmp_x_pre_den
    (2 * n + 2 * m - 3) (4 * m - 3)
    (2 * n + 2 * m - 3) (4 * m - 3) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))
    tmp_mul1_num tmp_mul1_den
    (n + n - 1) (m + m - 1)
    (n + n - 1) (m + m - 1) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))
    tmp_mul2_num tmp_mul2_den
    (n + n - 1) (m + m - 1)
    (n + n - 1) (m + m - 1) **
  IntArray.undef_full sub_tmp1 (2 * n + 2 * m - 3) **
  IntArray.undef_full sub_tmp2 (2 * n + 2 * m - 3) **
  rat_line_store_Z
    l1 a1_num a1_den b1_num b1_den c1_num c1_den
    n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den **
  rat_line_store_Z
    l2 a2_num a2_den b2_num b2_den c2_num c2_den
    n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den.

Definition line_intersection_xdiv_frame_Z
  (out_x tmp_x_pre tmp_det ws l1 l2 : addr)
  (out_x_num out_x_den out_y_num out_y_den : addr)
  (tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den
   tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den
   tmp_det_num tmp_det_den : addr)
  (sub_tmp1 sub_tmp2 : addr)
  (old_out_x_num_deg old_out_x_den_deg
   old_out_y_num_deg old_out_y_den_deg : Z)
  (a1_num a1_den b1_num b1_den c1_num c1_den : addr)
  (a2_num a2_den b2_num b2_den c2_num c2_den : addr)
  (n m : Z)
  (x_pre_num x_pre_den y_pre_num y_pre_den det_num det_den : list Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Assertion :=
  poly_frac_div_call_frame_Z
    out_x tmp_x_pre tmp_det
    out_x_num out_x_den
    tmp_x_pre_num tmp_x_pre_den tmp_det_num tmp_det_den
    old_out_x_num_deg old_out_x_den_deg
    (2 * n + 2 * m - 3) (4 * m - 3)
    x_pre_num x_pre_den det_num det_den **
  line_intersection_before_xdiv_Z
    ws l1 l2
    out_x_num out_x_den out_y_num out_y_den
    tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den
    tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den
    tmp_det_num tmp_det_den
    sub_tmp1 sub_tmp2
    old_out_x_num_deg old_out_x_den_deg
    old_out_y_num_deg old_out_y_den_deg
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den
    n m
    x_pre_num x_pre_den y_pre_num y_pre_den det_num det_den
    la1_num la1_den lb1_num lb1_den lc1_num lc1_den
    la2_num la2_den lb2_num lb2_den lc2_num lc2_den.

Definition line_intersection_ydiv_frame_Z
  (out_y tmp_y_pre tmp_det ws l1 l2 : addr)
  (out_x_num out_x_den out_y_num out_y_den : addr)
  (tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den
   tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den
   tmp_det_num tmp_det_den : addr)
  (sub_tmp1 sub_tmp2 : addr)
  (old_out_y_num_deg old_out_y_den_deg : Z)
  (a1_num a1_den b1_num b1_den c1_num c1_den : addr)
  (a2_num a2_den b2_num b2_den c2_num c2_den : addr)
  (n m : Z)
  (y_pre_num y_pre_den det_num det_den x_num x_den : list Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Assertion :=
  poly_frac_div_call_frame_Z
    out_y tmp_y_pre tmp_det
    out_y_num out_y_den
    tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den
    old_out_y_num_deg old_out_y_den_deg
    (2 * n + 2 * m - 3) (4 * m - 3)
    y_pre_num y_pre_den det_num det_den **
  line_intersection_before_ydiv_Z
    ws l1 l2
    out_x_num out_x_den out_y_num out_y_den
    tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den
    tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den
    tmp_det_num tmp_det_den
    sub_tmp1 sub_tmp2
    old_out_y_num_deg old_out_y_den_deg
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den
    n m
    y_pre_num y_pre_den det_num det_den x_num x_den
    la1_num la1_den lb1_num lb1_den lc1_num lc1_den
    la2_num la2_den lb2_num lb2_den lc2_num lc2_den.

Definition line_intersection_result_frame_Z
  (ws l1 l2 : addr)
  (out_x_num out_x_den out_y_num out_y_den : addr)
  (tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den
   tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den
   tmp_det_num tmp_det_den : addr)
  (sub_tmp1 sub_tmp2 : addr)
  (a1_num a1_den b1_num b1_den c1_num c1_den : addr)
  (a2_num a2_den b2_num b2_den c2_num c2_den : addr)
  (n m : Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Assertion :=
  rat_poly_store_Z (&(l2 # "rat_line" ->ₛ "C"))
    c2_num c2_den n m lc2_num lc2_den **
  rat_poly_store_Z (&(l2 # "rat_line" ->ₛ "B"))
    b2_num b2_den n m lb2_num lb2_den **
  rat_poly_store_Z (&(l2 # "rat_line" ->ₛ "A"))
    a2_num a2_den n m la2_num la2_den **
  rat_poly_store_Z (&(l1 # "rat_line" ->ₛ "C"))
    c1_num c1_den n m lc1_num lc1_den **
  rat_poly_store_Z (&(l1 # "rat_line" ->ₛ "B"))
    b1_num b1_den n m lb1_num lb1_den **
  rat_poly_store_Z (&(l1 # "rat_line" ->ₛ "A"))
    a1_num a1_den n m la1_num la1_den **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y"))
    out_y_num out_y_den (2 * n + 6 * m - 7) (2 * n + 6 * m - 7)
    (line_intersection_y_num_Z
       la1_num la1_den lb1_num lb1_den lc1_num lc1_den
       la2_num la2_den lb2_num lb2_den lc2_num lc2_den)
    (line_intersection_y_den_Z
       la1_num la1_den lb1_num lb1_den lc1_num lc1_den
       la2_num la2_den lb2_num lb2_den lc2_num lc2_den) **
  rat_poly_store_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x"))
    out_x_num out_x_den (2 * n + 6 * m - 7) (2 * n + 6 * m - 7)
    (line_intersection_x_num_Z
       la1_num la1_den lb1_num lb1_den lc1_num lc1_den
       la2_num la2_den lb2_num lb2_den lc2_num lc2_den)
    (line_intersection_x_den_Z
       la1_num la1_den lb1_num lb1_den lc1_num lc1_den
       la2_num la2_den lb2_num lb2_den lc2_num lc2_den) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))
    tmp_mul1_num tmp_mul1_den (2 * n - 1) (2 * m - 1)
    (2 * n - 1) (2 * m - 1) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))
    tmp_mul2_num tmp_mul2_den (2 * n - 1) (2 * m - 1)
    (2 * n - 1) (2 * m - 1) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))
    tmp_x_pre_num tmp_x_pre_den (2 * n + 2 * m - 3) (4 * m - 3)
    (2 * n + 2 * m - 3) (4 * m - 3) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))
    tmp_y_pre_num tmp_y_pre_den (2 * n + 2 * m - 3) (4 * m - 3)
    (2 * n + 2 * m - 3) (4 * m - 3) **
  rat_poly_store_undef_Z (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_det"))
    tmp_det_num tmp_det_den (2 * n + 2 * m - 3) (4 * m - 3)
    (2 * n + 2 * m - 3) (4 * m - 3) **
  IntArray.undef_full sub_tmp1 (2 * n + 2 * m - 3) **
  IntArray.undef_full sub_tmp2 (2 * n + 2 * m - 3).

Lemma rat_point_store_undef_Z_swap :
  forall p x_num_ptr x_den_ptr y_num_ptr y_den_ptr
         old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg
         x_num_cap x_den_cap y_num_cap y_den_cap,
    rat_point_store_undef_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr
      old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg
      x_num_cap x_den_cap y_num_cap y_den_cap
    |--
    rat_poly_store_undef_Z
      (&(p # "rat_point" ->ₛ "y"))
      y_num_ptr y_den_ptr old_y_num_deg old_y_den_deg y_num_cap y_den_cap **
    rat_poly_store_undef_Z
      (&(p # "rat_point" ->ₛ "x"))
      x_num_ptr x_den_ptr old_x_num_deg old_x_den_deg x_num_cap x_den_cap.
Proof.
  intros.
  unfold rat_point_store_undef_Z.
  sepcon_assoc_change.
  cancel.
Qed.

Lemma line_intersection_tail_reorder_Z :
  forall ws tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den
         tmp_det_num tmp_det_den sub_tmp1 sub_tmp2
         old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg
         old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
         old_tmp_det_num_deg old_tmp_det_den_deg n m,
    rat_poly_store_undef_Z
      (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))
      tmp_x_pre_num tmp_x_pre_den
      old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg
      (2 * n + 2 * m - 3) (4 * m - 3) **
    rat_poly_store_undef_Z
      (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))
      tmp_y_pre_num tmp_y_pre_den
      old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
      (2 * n + 2 * m - 3) (4 * m - 3) **
    rat_poly_store_undef_Z
      (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_det"))
      tmp_det_num tmp_det_den
      old_tmp_det_num_deg old_tmp_det_den_deg
      (2 * n + 2 * m - 3) (4 * m - 3) **
    &(ws # "rat_line_intersection_workspace" ->ₛ "sub_tmp1") # Ptr |-> sub_tmp1 **
    &(ws # "rat_line_intersection_workspace" ->ₛ "sub_tmp2") # Ptr |-> sub_tmp2 **
    IntArray.undef_full sub_tmp1 (2 * n + 2 * m - 3) **
    IntArray.undef_full sub_tmp2 (2 * n + 2 * m - 3)
    |--
    IntArray.undef_full sub_tmp2 (2 * n + 2 * m - 3) **
    IntArray.undef_full sub_tmp1 (2 * n + 2 * m - 3) **
    &(ws # "rat_line_intersection_workspace" ->ₛ "sub_tmp2") # Ptr |-> sub_tmp2 **
    &(ws # "rat_line_intersection_workspace" ->ₛ "sub_tmp1") # Ptr |-> sub_tmp1 **
    rat_poly_store_undef_Z
      (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_det"))
      tmp_det_num tmp_det_den
      old_tmp_det_num_deg old_tmp_det_den_deg
      (2 * n + 2 * m - 3) (4 * m - 3) **
    rat_poly_store_undef_Z
      (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))
      tmp_y_pre_num tmp_y_pre_den
      old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
      (2 * n + 2 * m - 3) (4 * m - 3) **
    rat_poly_store_undef_Z
      (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))
      tmp_x_pre_num tmp_x_pre_den
      old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg
      (2 * n + 2 * m - 3) (4 * m - 3).
Proof.
  intros.
  sepcon_assoc_change.
  let a2 := constr:(IntArray.undef_full sub_tmp2 (2 * n + 2 * m - 3)) in
  sepcon_lift a2.
  let a1 := constr:(IntArray.undef_full sub_tmp1 (2 * n + 2 * m - 3)) in
  sepcon_lift a1.
  let p2 := constr:(&(ws # "rat_line_intersection_workspace" ->ₛ "sub_tmp2") # Ptr |-> sub_tmp2) in
  sepcon_lift p2.
  let p1 := constr:(&(ws # "rat_line_intersection_workspace" ->ₛ "sub_tmp1") # Ptr |-> sub_tmp1) in
  sepcon_lift p1.
  let d := constr:(rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_det"))
    tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg
    (2 * n + 2 * m - 3) (4 * m - 3)) in
  sepcon_lift d.
  let y := constr:(rat_poly_store_undef_Z
    (&(ws # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))
    tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg
    (2 * n + 2 * m - 3) (4 * m - 3)) in
  sepcon_lift y.
  cancel.
Qed.

Ltac solve_line_intersection_poly_eval_mul_len :=
  repeat match goal with
  | H : Zlength _ = _ |- _ => rewrite H
  end;
  lia.

Ltac rewrite_line_intersection_poly_frac_mul_eval :=
  repeat match goal with
  | |- context [poly_eval_R (poly_frac_mul_num_Z ?a ?b) ?t] =>
      let Hm := fresh "Hmul_num" in
      assert (Hm :
        poly_eval_R (poly_frac_mul_num_Z a b) t =
        (poly_eval_R a t * poly_eval_R b t)%R) by
        (unfold poly_frac_mul_num_Z;
         apply poly_mul_Z_spec_R_correct;
         solve_line_intersection_poly_eval_mul_len);
      rewrite Hm; clear Hm
  | |- context [poly_eval_R (poly_frac_mul_den_Z ?a ?b) ?t] =>
      let Hm := fresh "Hmul_den" in
      assert (Hm :
        poly_eval_R (poly_frac_mul_den_Z a b) t =
        (poly_eval_R a t * poly_eval_R b t)%R) by
        (unfold poly_frac_mul_den_Z;
         apply poly_mul_Z_spec_R_correct;
         solve_line_intersection_poly_eval_mul_len);
      rewrite Hm; clear Hm
  end.

Ltac prove_line_intersection_point_by_rewrites :=
  unfold rat_line_point_spec_R;
  intro t;
  match goal with
  | |- poly_eval_R
         (rat_line_lhs_num_Z ?a_num ?a_den ?b_num ?b_den ?c_num ?c_den
            ?x_num ?x_den ?y_num ?y_den) ?t = 0%R =>
      let Hax_num_len := fresh "Hax_num_len" in
      let Hax_den_len := fresh "Hax_den_len" in
      let Hby_num_len := fresh "Hby_num_len" in
      let Hby_den_len := fresh "Hby_den_len" in
      let Haxby_num_pos := fresh "Haxby_num_pos" in
      let Haxby_den_pos := fresh "Haxby_den_pos" in
      let Hax := fresh "Hax" in
      let Hby := fresh "Hby" in
      let Haxby := fresh "Haxby" in
      let Hlhs := fresh "Hlhs" in
      assert (Hax_num_len :
        Zlength (rat_line_ax_num_Z a_num x_num) =
        Zlength a_num + Zlength x_num - 1)
        by (unfold rat_line_ax_num_Z;
            rewrite poly_frac_mul_num_Zlength by lia; lia);
      assert (Hax_den_len :
        Zlength (rat_line_ax_den_Z a_den x_den) =
        Zlength a_den + Zlength x_den - 1)
        by (unfold rat_line_ax_den_Z;
            rewrite poly_frac_mul_den_Zlength by lia; lia);
      assert (Hby_num_len :
        Zlength (rat_line_by_num_Z b_num y_num) =
        Zlength b_num + Zlength y_num - 1)
        by (unfold rat_line_by_num_Z;
            rewrite poly_frac_mul_num_Zlength by lia; lia);
      assert (Hby_den_len :
        Zlength (rat_line_by_den_Z b_den y_den) =
        Zlength b_den + Zlength y_den - 1)
        by (unfold rat_line_by_den_Z;
            rewrite poly_frac_mul_den_Zlength by lia; lia);
      assert (Haxby_num_pos :
        1 <= Zlength (rat_line_axby_num_Z
          a_num a_den b_num b_den x_num x_den y_num y_den))
        by (unfold rat_line_axby_num_Z;
            rewrite poly_frac_add_num_Zlength;
            try rewrite Hax_num_len; try rewrite Hax_den_len;
            try rewrite Hby_num_len; try rewrite Hby_den_len; lia);
      assert (Haxby_den_pos :
        1 <= Zlength (rat_line_axby_den_Z a_den b_den x_den y_den))
        by (unfold rat_line_axby_den_Z;
            rewrite poly_frac_add_den_Zlength;
            try rewrite Hax_den_len; try rewrite Hby_den_len; lia);
      assert (Hax :
        poly_frac_mul_spec_R a_num a_den x_num x_den
          (rat_line_ax_num_Z a_num x_num)
          (rat_line_ax_den_Z a_den x_den))
        by (unfold rat_line_ax_num_Z, rat_line_ax_den_Z;
            apply poly_frac_mul_spec_R_intro;
            apply poly_mul_Z_spec_R_correct; lia);
      assert (Hby :
        poly_frac_mul_spec_R b_num b_den y_num y_den
          (rat_line_by_num_Z b_num y_num)
          (rat_line_by_den_Z b_den y_den))
        by (unfold rat_line_by_num_Z, rat_line_by_den_Z;
            apply poly_frac_mul_spec_R_intro;
            apply poly_mul_Z_spec_R_correct; lia);
      assert (Haxby :
        poly_frac_add_spec_R
          (rat_line_ax_num_Z a_num x_num)
          (rat_line_ax_den_Z a_den x_den)
          (rat_line_by_num_Z b_num y_num)
          (rat_line_by_den_Z b_den y_den)
          (rat_line_axby_num_Z a_num a_den b_num b_den
             x_num x_den y_num y_den)
          (rat_line_axby_den_Z a_den b_den x_den y_den))
        by (unfold rat_line_axby_num_Z, rat_line_axby_den_Z;
            apply poly_frac_add_spec_R_intro;
            apply poly_mul_Z_spec_R_correct;
            try rewrite Hax_num_len; try rewrite Hax_den_len;
            try rewrite Hby_num_len; try rewrite Hby_den_len; lia);
      assert (Hlhs :
        poly_frac_add_spec_R
          (rat_line_axby_num_Z a_num a_den b_num b_den
             x_num x_den y_num y_den)
          (rat_line_axby_den_Z a_den b_den x_den y_den)
          c_num c_den
          (rat_line_lhs_num_Z a_num a_den b_num b_den c_num c_den
             x_num x_den y_num y_den)
          (rat_line_lhs_den_Z a_den b_den c_den x_den y_den))
        by (unfold rat_line_lhs_num_Z, rat_line_lhs_den_Z;
            apply poly_frac_add_spec_R_intro;
            apply poly_mul_Z_spec_R_correct;
            try exact Haxby_num_pos; try exact Haxby_den_pos; lia);
      let Hlhs_num := fresh "Hlhs_num" in
      destruct Hlhs as [Hlhs_num _];
      specialize (Hlhs_num t); rewrite Hlhs_num; clear Hlhs_num;
      let Haxby_num := fresh "Haxby_num" in
      let Haxby_den := fresh "Haxby_den" in
      destruct Haxby as [Haxby_num Haxby_den];
      specialize (Haxby_num t); specialize (Haxby_den t);
      rewrite Haxby_num, Haxby_den; clear Haxby_num Haxby_den;
      let Hax_num := fresh "Hax_num" in
      let Hax_den := fresh "Hax_den" in
      destruct Hax as [Hax_num Hax_den];
      specialize (Hax_num t); specialize (Hax_den t);
      rewrite Hax_num, Hax_den; clear Hax_num Hax_den;
      let Hby_num := fresh "Hby_num" in
      let Hby_den := fresh "Hby_den" in
      destruct Hby as [Hby_num Hby_den];
      specialize (Hby_num t); specialize (Hby_den t);
      rewrite Hby_num, Hby_den; clear Hby_num Hby_den;
      lazymatch goal with
      | Hxdiv : poly_frac_div_spec_R _ _ _ _ _ _ |- _ =>
          let Hnum := fresh "Hxdiv_num" in
          let Hden := fresh "Hxdiv_den" in
          destruct Hxdiv as [Hnum Hden];
          specialize (Hnum t); specialize (Hden t);
          rewrite Hnum, Hden; clear Hnum Hden
      end;
      lazymatch goal with
      | Hydiv : poly_frac_div_spec_R _ _ _ _ _ _ |- _ =>
          let Hnum := fresh "Hydiv_num" in
          let Hden := fresh "Hydiv_den" in
          destruct Hydiv as [Hnum Hden];
          specialize (Hnum t); specialize (Hden t);
          rewrite Hnum, Hden; clear Hnum Hden
      end;
      lazymatch goal with
      | Hxpre : poly_frac_sub_spec_R _ _ _ _ _ _ |- _ =>
          let Hnum := fresh "Hxpre_num" in
          let Hden := fresh "Hxpre_den" in
          destruct Hxpre as [Hnum Hden];
          specialize (Hnum t); specialize (Hden t);
          rewrite Hnum, Hden; clear Hnum Hden
      end;
      lazymatch goal with
      | Hypre : poly_frac_sub_spec_R _ _ _ _ _ _ |- _ =>
          let Hnum := fresh "Hypre_num" in
          let Hden := fresh "Hypre_den" in
          destruct Hypre as [Hnum Hden];
          specialize (Hnum t); specialize (Hden t);
          rewrite Hnum, Hden; clear Hnum Hden
      end;
      lazymatch goal with
      | Hdet : poly_frac_sub_spec_R _ _ _ _ _ _ |- _ =>
          let Hnum := fresh "Hdet_num" in
          let Hden := fresh "Hdet_den" in
          destruct Hdet as [Hnum Hden];
          specialize (Hnum t); specialize (Hden t);
          rewrite Hnum, Hden; clear Hnum Hden
      end;
      rewrite_line_intersection_poly_frac_mul_eval;
      ring
  end.

Lemma line_x_pre_spec_R_correct :
  forall b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den,
    1 <= Zlength b1_num ->
    1 <= Zlength b1_den ->
    1 <= Zlength c1_num ->
    1 <= Zlength c1_den ->
    1 <= Zlength b2_num ->
    1 <= Zlength b2_den ->
    1 <= Zlength c2_num ->
    1 <= Zlength c2_den ->
    poly_frac_sub_spec_R
      (poly_frac_mul_num_Z b1_num c2_num)
      (poly_frac_mul_den_Z b1_den c2_den)
      (poly_frac_mul_num_Z b2_num c1_num)
      (poly_frac_mul_den_Z b2_den c1_den)
      (line_x_pre_num_Z b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den)
      (line_x_pre_den_Z b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den).
Proof.
  intros.
  unfold line_x_pre_num_Z, line_x_pre_den_Z.
  apply poly_frac_sub_spec_R_intro; apply poly_mul_Z_spec_R_correct;
  repeat rewrite ?poly_frac_mul_num_Zlength, ?poly_frac_mul_den_Zlength by lia;
  lia.
Qed.

Lemma line_y_pre_spec_R_correct :
  forall a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den,
    1 <= Zlength a1_num ->
    1 <= Zlength a1_den ->
    1 <= Zlength c1_num ->
    1 <= Zlength c1_den ->
    1 <= Zlength a2_num ->
    1 <= Zlength a2_den ->
    1 <= Zlength c2_num ->
    1 <= Zlength c2_den ->
    poly_frac_sub_spec_R
      (poly_frac_mul_num_Z c1_num a2_num)
      (poly_frac_mul_den_Z c1_den a2_den)
      (poly_frac_mul_num_Z c2_num a1_num)
      (poly_frac_mul_den_Z c2_den a1_den)
      (line_y_pre_num_Z a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den)
      (line_y_pre_den_Z a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den).
Proof.
  intros.
  unfold line_y_pre_num_Z, line_y_pre_den_Z.
  apply poly_frac_sub_spec_R_intro; apply poly_mul_Z_spec_R_correct;
  repeat rewrite ?poly_frac_mul_num_Zlength, ?poly_frac_mul_den_Zlength by lia;
  lia.
Qed.

Lemma line_det_spec_R_correct :
  forall a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den,
    1 <= Zlength a1_num ->
    1 <= Zlength a1_den ->
    1 <= Zlength b1_num ->
    1 <= Zlength b1_den ->
    1 <= Zlength a2_num ->
    1 <= Zlength a2_den ->
    1 <= Zlength b2_num ->
    1 <= Zlength b2_den ->
    poly_frac_sub_spec_R
      (poly_frac_mul_num_Z a1_num b2_num)
      (poly_frac_mul_den_Z a1_den b2_den)
      (poly_frac_mul_num_Z a2_num b1_num)
      (poly_frac_mul_den_Z a2_den b1_den)
      (line_det_num_Z a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den)
      (line_det_den_Z a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den).
Proof.
  intros.
  unfold line_det_num_Z, line_det_den_Z.
  apply poly_frac_sub_spec_R_intro; apply poly_mul_Z_spec_R_correct;
  repeat rewrite ?poly_frac_mul_num_Zlength, ?poly_frac_mul_den_Zlength by lia;
  lia.
Qed.

Lemma line_intersection_spec_R_correct :
  forall a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den n m,
    1 <= n ->
    1 <= m ->
    Zlength a1_num = n ->
    Zlength b1_num = n ->
    Zlength c1_num = n ->
    Zlength a2_num = n ->
    Zlength b2_num = n ->
    Zlength c2_num = n ->
    Zlength a1_den = m ->
    Zlength b1_den = m ->
    Zlength c1_den = m ->
    Zlength a2_den = m ->
    Zlength b2_den = m ->
    Zlength c2_den = m ->
    line_intersection_spec_R
      a1_num a1_den b1_num b1_den c1_num c1_den
      a2_num a2_den b2_num b2_den c2_num c2_den
      (line_intersection_x_num_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den)
      (line_intersection_x_den_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den)
      (line_intersection_y_num_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den)
      (line_intersection_y_den_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den).
Proof.
  intros.
  pose proof (line_intersection_coord_Zlength
    a1_num a1_den b1_num b1_den c1_num c1_den
    a2_num a2_den b2_num b2_den c2_num c2_den n m
    H H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12)
    as [Hx_num_len [Hx_den_len [Hy_num_len Hy_den_len]]].
  assert (Hxpre :
    poly_frac_sub_spec_R
      (poly_frac_mul_num_Z b1_num c2_num)
      (poly_frac_mul_den_Z b1_den c2_den)
      (poly_frac_mul_num_Z b2_num c1_num)
      (poly_frac_mul_den_Z b2_den c1_den)
      (line_x_pre_num_Z b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den)
      (line_x_pre_den_Z b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den)).
  { apply line_x_pre_spec_R_correct; rewrite ?H2, ?H3, ?H5, ?H6, ?H8, ?H9, ?H11, ?H12; lia. }
  assert (Hypre :
    poly_frac_sub_spec_R
      (poly_frac_mul_num_Z c1_num a2_num)
      (poly_frac_mul_den_Z c1_den a2_den)
      (poly_frac_mul_num_Z c2_num a1_num)
      (poly_frac_mul_den_Z c2_den a1_den)
      (line_y_pre_num_Z a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den)
      (line_y_pre_den_Z a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den)).
  { apply line_y_pre_spec_R_correct; rewrite ?H1, ?H3, ?H4, ?H6, ?H7, ?H9, ?H10, ?H12; lia. }
  assert (Hdet :
    poly_frac_sub_spec_R
      (poly_frac_mul_num_Z a1_num b2_num)
      (poly_frac_mul_den_Z a1_den b2_den)
      (poly_frac_mul_num_Z a2_num b1_num)
      (poly_frac_mul_den_Z a2_den b1_den)
      (line_det_num_Z a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den)
      (line_det_den_Z a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den)).
  { apply line_det_spec_R_correct; rewrite ?H1, ?H2, ?H4, ?H5, ?H7, ?H8, ?H10, ?H11; lia. }
  assert (Hxdiv :
    poly_frac_div_spec_R
      (line_x_pre_num_Z b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den)
      (line_x_pre_den_Z b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den)
      (line_det_num_Z a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den)
      (line_det_den_Z a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den)
      (line_intersection_x_num_Z a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den)
      (line_intersection_x_den_Z a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den)).
  { unfold line_intersection_x_num_Z, line_intersection_x_den_Z.
    apply poly_frac_div_spec_R_intro.
    - apply poly_mul_Z_spec_R_correct.
      + rewrite (line_x_pre_num_Zlength
          b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den
          n m) by lia.
        lia.
      + rewrite (line_det_den_Zlength
          a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
          m) by lia.
        lia.
    - apply poly_mul_Z_spec_R_correct.
      + rewrite (line_x_pre_den_Zlength
          b1_num b1_den c1_num c1_den b2_num b2_den c2_num c2_den
          m) by lia.
        lia.
      + rewrite (line_det_num_Zlength
          a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
          n m) by lia.
        lia. }
  assert (Hydiv :
    poly_frac_div_spec_R
      (line_y_pre_num_Z a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den)
      (line_y_pre_den_Z a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den)
      (line_det_num_Z a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den)
      (line_det_den_Z a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den)
      (line_intersection_y_num_Z a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den)
      (line_intersection_y_den_Z a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den)).
  { unfold line_intersection_y_num_Z, line_intersection_y_den_Z.
    apply poly_frac_div_spec_R_intro.
    - apply poly_mul_Z_spec_R_correct.
      + rewrite (line_y_pre_num_Zlength
          a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den
          n m) by lia.
        lia.
      + rewrite (line_det_den_Zlength
          a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
          m) by lia.
        lia.
    - apply poly_mul_Z_spec_R_correct.
      + rewrite (line_y_pre_den_Zlength
          a1_num a1_den c1_num c1_den a2_num a2_den c2_num c2_den
          m) by lia.
        lia.
      + rewrite (line_det_num_Zlength
          a1_num a1_den b1_num b1_den a2_num a2_den b2_num b2_den
          n m) by lia.
        lia. }
  unfold line_intersection_spec_R.
  split; prove_line_intersection_point_by_rewrites.
Qed.

Lemma line_intersection_result_ok_intro_Z :
  forall a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den n m,
    line_intersection_dims_ok_Z n m ->
    line_intersection_input_wf_Z
      a1_num a1_den b1_num b1_den c1_num c1_den
      a2_num a2_den b2_num b2_den c2_num c2_den n m ->
    line_intersection_all_int_safe_Z
      a1_num a1_den b1_num b1_den c1_num c1_den
      a2_num a2_den b2_num b2_den c2_num c2_den ->
    line_intersection_result_ok_Z
      a1_num a1_den b1_num b1_den c1_num c1_den
      a2_num a2_den b2_num b2_den c2_num c2_den
      (line_intersection_x_num_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den)
      (line_intersection_x_den_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den)
      (line_intersection_y_num_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den)
      (line_intersection_y_den_Z
         a1_num a1_den b1_num b1_den c1_num c1_den
         a2_num a2_den b2_num b2_den c2_num c2_den).
Proof.
  intros.
  unfold line_intersection_result_ok_Z.
  split.
  - unfold line_intersection_input_wf_Z in H0.
    destruct H0 as [Hl1 [Hl2 _]].
    unfold rat_line_wf_Z in Hl1, Hl2.
    destruct Hl1 as [Ha1 [Hb1 Hc1]].
    destruct Hl2 as [Ha2 [Hb2 Hc2]].
    unfold rat_poly_wf_Z in Ha1, Hb1, Hc1, Ha2, Hb2, Hc2.
    destruct Ha1 as [Ha1_num [Ha1_den _]].
    destruct Hb1 as [Hb1_num [Hb1_den _]].
    destruct Hc1 as [Hc1_num [Hc1_den _]].
    destruct Ha2 as [Ha2_num [Ha2_den _]].
    destruct Hb2 as [Hb2_num [Hb2_den _]].
    destruct Hc2 as [Hc2_num [Hc2_den _]].
    apply line_intersection_spec_R_correct with (n := n) (m := m);
      try assumption;
      unfold line_intersection_dims_ok_Z in H; lia.
  - unfold line_intersection_coeff_in_range_Z.
    unfold line_intersection_all_int_safe_Z in H1.
    destruct H1 as [_ [_ [_ [Hx Hy]]]].
    unfold line_intersection_x_int_safe_Z in Hx.
    unfold line_intersection_y_int_safe_Z in Hy.
    unfold poly_frac_div_int_safe_Z in Hx, Hy.
    destruct Hx as [Hx_num Hx_den].
    destruct Hy as [Hy_num Hy_den].
    unfold poly_mul_int_safe_Z in Hx_num, Hx_den, Hy_num, Hy_den.
    destruct Hx_num as [Hx_num _].
    destruct Hx_den as [Hx_den _].
    destruct Hy_num as [Hy_num _].
    destruct Hy_den as [Hy_den _].
    unfold line_intersection_x_num_Z, line_intersection_x_den_Z,
      line_intersection_y_num_Z, line_intersection_y_den_Z,
      poly_frac_div_num_Z, poly_frac_div_den_Z.
    split; [exact Hx_num|].
    split; [exact Hx_den|].
    split; [exact Hy_num| exact Hy_den].
Qed.
