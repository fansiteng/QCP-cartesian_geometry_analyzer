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
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_geo_goal.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_geo_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.angle_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_intersection_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Local Open Scope sac.

Ltac split_andp_right :=
  repeat match goal with
  | |- _ |-- _ && _ => apply _derivable1_andp_intros
  end.

Ltac solve_line_intersection_common_atom :=
  first [ reflexivity | assumption | cbn; lia | csimpl; reflexivity ].

Ltac solve_line_intersection_common_ctx :=
  unfold line_intersection_common_ctx_Z;
  repeat match goal with
  | |- _ /\ _ => split; [solve_line_intersection_common_atom |]
  end;
  solve_line_intersection_common_atom.

Ltac solve_line_intersection_common_ctx_from_hyp :=
  match goal with
  | H : ?P |- _ =>
      lazymatch P with
      | context [line_intersection_common_ctx_Z] =>
      first
        [ exact H
        | let Hctx := fresh "Hctx" in
          pose proof H as Hctx;
          unfold line_intersection_common_ctx_Z in Hctx;
          repeat destruct Hctx as [? Hctx];
          assumption ]
      end
  end.

Ltac solve_line_intersection_common_tail_from_hyp :=
  multimatch goal with
  | H : ?P |- _ =>
      lazymatch P with
      | context [line_intersection_common_ctx_Z] =>
      let Hctx := fresh "Hctx" in
      pose proof H as Hctx;
      unfold line_intersection_common_ctx_Z in Hctx;
      repeat first
        [ assumption
        | progress (destruct Hctx as [? Hctx]) ];
      assumption
      end
  end.

Ltac expose_line_intersection_common_ctx :=
  match goal with
  | H : ?P |- _ =>
      lazymatch P with
      | context [line_intersection_common_ctx_Z] =>
      let Hctx := fresh "Hctx" in
      pose proof H as Hctx;
      unfold line_intersection_common_ctx_Z in Hctx;
      repeat lazymatch type of Hctx with
      | _ /\ _ => destruct Hctx as [? Hctx]
      end
      end
  end.

Ltac prove_line_intersection_result_ok_from_ctx :=
  eapply line_intersection_result_ok_intro_Z;
  let Hctx := fresh "Hctx" in
  match goal with
  | H : ?P |- _ =>
      lazymatch P with
      | context [line_intersection_common_ctx_Z] =>
          pose proof H as Hctx;
          unfold line_intersection_common_ctx_Z in Hctx;
          repeat first [ eassumption | progress (destruct Hctx as [? Hctx]) ]
      end
  end.

Ltac solve_wit1_mul_ready :=
  match goal with
  | Hdims : line_intersection_dims_ok_Z ?n ?m,
    Hwf : line_intersection_input_wf_Z _ _ _ _ _ _ _ _ _ _ _ _ ?n ?m
    |- poly_frac_mul_call_ready_Z _ _ _ _ ?n ?m =>
      unfold line_intersection_dims_ok_Z in Hdims;
      destruct Hdims as [Hn [Hm [H2n [H2m _]]]];
      unfold line_intersection_input_wf_Z in Hwf;
      destruct Hwf as [Hl1 [Hl2 _]];
      unfold rat_line_wf_Z in Hl1, Hl2;
      destruct Hl1 as [HA1 [HB1 HC1]];
      destruct Hl2 as [HA2 [HB2 HC2]];
      match goal with
      | Hsafe : line_intersection_all_int_safe_Z _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
          unfold line_intersection_all_int_safe_Z in Hsafe;
          destruct Hsafe as [Hx _]
      | _ => idtac
      end;
      match goal with
      | Hx : line_x_pre_int_safe_Z _ _ _ _ _ _ _ _ |- _ =>
          unfold line_x_pre_int_safe_Z in Hx;
          destruct Hx as [Hmul1 [Hmul2 _]]
      end;
      unfold poly_frac_mul_call_ready_Z;
      split; [exact Hn|];
      split; [exact Hm|];
      split; [replace (n + n - 1) with (2 * n - 1) by lia; exact H2n|];
      split; [replace (m + m - 1) with (2 * m - 1) by lia; exact H2m|];
      split; [unfold rat_poly_pair_wf_Z; split; assumption| assumption]
  end.

Ltac solve_line_intersection_xpre_sub_ready :=
  match goal with
  | Hdims : line_intersection_dims_ok_Z ?n ?m,
    Hwf : line_intersection_input_wf_Z _ _ _ _ _ _ _ _ _ _ _ _ ?n ?m
    |- poly_frac_sub_call_ready_Z _ _ _ _ (2 * ?n - 1) (2 * ?m - 1) =>
      unfold line_intersection_dims_ok_Z in Hdims;
      destruct Hdims as [Hn [Hm [_ [_ [Hsub_num [Hsub_den _]]]]]];
      unfold line_intersection_input_wf_Z in Hwf;
      destruct Hwf as [Hl1 [Hl2 [_ [_ [_ [Hden _]]]]]];
      unfold rat_line_wf_Z in Hl1, Hl2;
      destruct Hl1 as [_ [HB1 HC1]];
      destruct Hl2 as [_ [HB2 HC2]];
      unfold rat_poly_wf_Z in HB1, HC1, HB2, HC2;
      destruct HB1 as [HB1n [HB1d _]];
      destruct HC1 as [HC1n [HC1d _]];
      destruct HB2 as [HB2n [HB2d _]];
      destruct HC2 as [HC2n [HC2d _]];
      unfold line_intersection_den_nonzero_Z in Hden;
      destruct Hden as [Hnz_b1c2 [Hnz_b2c1 _]];
      match goal with
      | Hsafe : line_intersection_all_int_safe_Z _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
          unfold line_intersection_all_int_safe_Z in Hsafe;
          destruct Hsafe as [Hx _]
      | _ => idtac
      end;
      match goal with
      | Hx : line_x_pre_int_safe_Z _ _ _ _ _ _ _ _ |- _ =>
          unfold line_x_pre_int_safe_Z in Hx;
          destruct Hx as [_ [_ Hsub]];
          clear - Hn Hm Hsub_num Hsub_den Hnz_b1c2 Hnz_b2c1 Hsub
            HB1n HB1d HC1n HC1d HB2n HB2d HC2n HC2d;
          unfold poly_frac_sub_call_ready_Z;
          split; [lia|];
          split; [lia|];
          split; [replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia; exact Hsub_num|];
          split; [replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia; exact Hsub_den|];
          split;
          [ unfold rat_poly_pair_wf_Z; split;
            [ unfold rat_poly_wf_Z; split;
              [ rewrite poly_frac_mul_num_Zlength by (try rewrite HB1n; try rewrite HC2n; lia);
                rewrite HB1n, HC2n; lia
              | split;
                [ rewrite poly_frac_mul_den_Zlength by (try rewrite HB1d; try rewrite HC2d; lia);
                  rewrite HB1d, HC2d; lia
                | exact Hnz_b1c2 ] ]
            | unfold rat_poly_wf_Z; split;
              [ rewrite poly_frac_mul_num_Zlength by (try rewrite HB2n; try rewrite HC1n; lia);
                rewrite HB2n, HC1n; lia
              | split;
                [ rewrite poly_frac_mul_den_Zlength by (try rewrite HB2d; try rewrite HC1d; lia);
                  rewrite HB2d, HC1d; lia
                | exact Hnz_b2c1 ] ] ]
          | exact Hsub ]
      end
  end.

Ltac solve_line_intersection_ypre_mul1_ready :=
  match goal with
  | Hdims : line_intersection_dims_ok_Z ?n ?m,
    Hwf : line_intersection_input_wf_Z _ _ _ _ _ _ _ _ _ _ _ _ ?n ?m
    |- poly_frac_mul_call_ready_Z _ _ _ _ ?n ?m =>
      unfold line_intersection_dims_ok_Z in Hdims;
      destruct Hdims as [Hn [Hm [H2n [H2m _]]]];
      unfold line_intersection_input_wf_Z in Hwf;
      destruct Hwf as [Hl1 [Hl2 _]];
      unfold rat_line_wf_Z in Hl1, Hl2;
      destruct Hl1 as [_ [_ HC1]];
      destruct Hl2 as [HA2 [_ _]];
      match goal with
      | Hsafe : line_intersection_all_int_safe_Z _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
          unfold line_intersection_all_int_safe_Z in Hsafe;
          destruct Hsafe as [_ [Hy _]]
      | _ => fail "missing line_intersection_all_int_safe_Z"
      end;
      match goal with
      | Hy : line_y_pre_int_safe_Z _ _ _ _ _ _ _ _ |- _ =>
          unfold line_y_pre_int_safe_Z in Hy;
          destruct Hy as [Hmul _]
      end;
      unfold poly_frac_mul_call_ready_Z;
      split; [exact Hn|];
      split; [exact Hm|];
      split; [replace (n + n - 1) with (2 * n - 1) by lia; exact H2n|];
      split; [replace (m + m - 1) with (2 * m - 1) by lia; exact H2m|];
      split; [unfold rat_poly_pair_wf_Z; split; assumption| assumption]
  end.

Ltac solve_line_intersection_ypre_mul2_ready :=
  match goal with
  | Hdims : line_intersection_dims_ok_Z ?n ?m,
    Hwf : line_intersection_input_wf_Z _ _ _ _ _ _ _ _ _ _ _ _ ?n ?m
    |- poly_frac_mul_call_ready_Z _ _ _ _ ?n ?m =>
      unfold line_intersection_dims_ok_Z in Hdims;
      destruct Hdims as [Hn [Hm [H2n [H2m _]]]];
      unfold line_intersection_input_wf_Z in Hwf;
      destruct Hwf as [Hl1 [Hl2 _]];
      unfold rat_line_wf_Z in Hl1, Hl2;
      destruct Hl1 as [HA1 [_ _]];
      destruct Hl2 as [_ [_ HC2]];
      match goal with
      | Hsafe : line_intersection_all_int_safe_Z _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
          unfold line_intersection_all_int_safe_Z in Hsafe;
          destruct Hsafe as [_ [Hy _]]
      | _ => fail "missing line_intersection_all_int_safe_Z"
      end;
      match goal with
      | Hy : line_y_pre_int_safe_Z _ _ _ _ _ _ _ _ |- _ =>
          unfold line_y_pre_int_safe_Z in Hy;
          destruct Hy as [_ [Hmul _]]
      end;
      unfold poly_frac_mul_call_ready_Z;
      split; [exact Hn|];
      split; [exact Hm|];
      split; [replace (n + n - 1) with (2 * n - 1) by lia; exact H2n|];
      split; [replace (m + m - 1) with (2 * m - 1) by lia; exact H2m|];
      split; [unfold rat_poly_pair_wf_Z; split; assumption| assumption]
  end.

Ltac solve_line_intersection_ypre_sub_ready :=
  match goal with
  | Hdims : line_intersection_dims_ok_Z ?n ?m,
    Hwf : line_intersection_input_wf_Z _ _ _ _ _ _ _ _ _ _ _ _ ?n ?m
    |- poly_frac_sub_call_ready_Z _ _ _ _ (2 * ?n - 1) (2 * ?m - 1) =>
      unfold line_intersection_dims_ok_Z in Hdims;
      destruct Hdims as [Hn [Hm [_ [_ [Hsub_num [Hsub_den _]]]]]];
      unfold line_intersection_input_wf_Z in Hwf;
      destruct Hwf as [Hl1 [Hl2 [_ [_ [_ [Hden _]]]]]];
      unfold rat_line_wf_Z in Hl1, Hl2;
      destruct Hl1 as [HA1 [_ HC1]];
      destruct Hl2 as [HA2 [_ HC2]];
      unfold rat_poly_wf_Z in HA1, HC1, HA2, HC2;
      destruct HA1 as [HA1n [HA1d _]];
      destruct HC1 as [HC1n [HC1d _]];
      destruct HA2 as [HA2n [HA2d _]];
      destruct HC2 as [HC2n [HC2d _]];
      unfold line_intersection_den_nonzero_Z in Hden;
      destruct Hden as [_ [_ [Hnz_c1a2 [Hnz_c2a1 _]]]];
      match goal with
      | Hsafe : line_intersection_all_int_safe_Z _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
          unfold line_intersection_all_int_safe_Z in Hsafe;
          destruct Hsafe as [_ [Hy _]]
      | _ => fail "missing line_intersection_all_int_safe_Z"
      end;
      match goal with
      | Hy : line_y_pre_int_safe_Z _ _ _ _ _ _ _ _ |- _ =>
          unfold line_y_pre_int_safe_Z in Hy;
          destruct Hy as [_ [_ Hsub]];
          clear - Hn Hm Hsub_num Hsub_den Hnz_c1a2 Hnz_c2a1 Hsub
            HC1n HC1d HA2n HA2d HC2n HC2d HA1n HA1d;
          unfold poly_frac_sub_call_ready_Z;
          split; [lia|];
          split; [lia|];
          split; [replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia; exact Hsub_num|];
          split; [replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia; exact Hsub_den|];
          split;
          [ unfold rat_poly_pair_wf_Z; split;
            [ unfold rat_poly_wf_Z; split;
              [ rewrite poly_frac_mul_num_Zlength by (try rewrite HC1n; try rewrite HA2n; lia);
                rewrite HC1n, HA2n; lia
              | split;
                [ rewrite poly_frac_mul_den_Zlength by (try rewrite HC1d; try rewrite HA2d; lia);
                  rewrite HC1d, HA2d; lia
                | exact Hnz_c1a2 ] ]
            | unfold rat_poly_wf_Z; split;
              [ rewrite poly_frac_mul_num_Zlength by (try rewrite HC2n; try rewrite HA1n; lia);
                rewrite HC2n, HA1n; lia
              | split;
                [ rewrite poly_frac_mul_den_Zlength by (try rewrite HC2d; try rewrite HA1d; lia);
                  rewrite HC2d, HA1d; lia
                | exact Hnz_c2a1 ] ] ]
          | exact Hsub ]
      end
  end.

Ltac solve_line_intersection_det_mul1_ready :=
  eapply line_intersection_det_mul1_call_ready_Z;
  solve_line_intersection_common_tail_from_hyp.

Ltac solve_line_intersection_det_mul2_ready :=
  eapply line_intersection_det_mul2_call_ready_Z;
  solve_line_intersection_common_tail_from_hyp.

Ltac solve_line_intersection_det_sub_ready :=
  eapply line_intersection_det_sub_call_ready_Z;
  solve_line_intersection_common_tail_from_hyp.

Lemma proof_of_line_intersection_impl_entail_wit_1 : line_intersection_impl_entail_wit_1.
Proof.
  right.
  intros.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    solve_wit1_mul_ready.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx.
  - unfold line_intersection_init_frame_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_2 : line_intersection_impl_entail_wit_2.
Proof.
  left.
  intros.
  Exists ws_sub_tmp1_2 ws_sub_tmp2_2.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    expose_line_intersection_common_ctx.
    solve_wit1_mul_ready.
  - rewrite PreH4, PreH5.
    unfold line_intersection_init_frame_Z, rat_line_store_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_3 : line_intersection_impl_entail_wit_3.
Proof.
  left.
  intros.
  Exists ws_sub_tmp1_2 ws_sub_tmp2_2.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    expose_line_intersection_common_ctx.
    solve_line_intersection_xpre_sub_ready.
  - rewrite PreH3, PreH4, PreH5.
    unfold line_intersection_init_frame_Z, poly_frac_sub_call_frame_Z.
    unfold line_intersection_xpre_frame_Z, rat_line_store_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_4 : line_intersection_impl_entail_wit_4.
Proof.
  right.
  intros.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    expose_line_intersection_common_ctx.
    solve_line_intersection_ypre_mul1_ready.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - rewrite PreH3.
    unfold rat_line_store_Z.
    unfold line_x_pre_num_Z, line_x_pre_den_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia.
    lazymatch goal with
    | |- context [IntArray.full ?buf ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full buf k l)
    end.
    lazymatch goal with
    | |- context [IntArray.full ?buf ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full buf k l)
    end.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_5 : line_intersection_impl_entail_wit_5.
Proof.
  right.
  intros.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    expose_line_intersection_common_ctx.
    solve_line_intersection_ypre_mul2_ready.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - rewrite PreH3, PreH4, PreH5.
    unfold rat_line_store_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_6 : line_intersection_impl_entail_wit_6.
Proof.
  right.
  intros.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    expose_line_intersection_common_ctx.
    solve_line_intersection_ypre_sub_ready.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - rewrite PreH3, PreH4, PreH5.
    unfold rat_line_store_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_7 : line_intersection_impl_entail_wit_7.
Proof.
  right.
  intros.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    eapply (line_intersection_det_mul1_call_ready_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m);
    pose proof PreH2 as Hctx;
    unfold line_intersection_common_ctx_Z in Hctx;
    repeat first [ eassumption | progress (destruct Hctx as [? Hctx]) ].
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - rewrite PreH4, PreH5.
    expose_line_intersection_common_ctx.
    lazymatch goal with
    | H : tmp_x_pre = _ |- context [tmp_x_pre] => rewrite H
    end.
    unfold rat_line_store_Z.
    unfold line_y_pre_num_Z, line_y_pre_den_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia.
    lazymatch goal with
    | |- context [IntArray.full ?buf ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full buf k l)
    end.
    lazymatch goal with
    | |- context [IntArray.full ?buf ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full buf k l)
    end.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_8 : line_intersection_impl_entail_wit_8.
Proof.
  right.
  intros.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    eapply (line_intersection_det_mul2_call_ready_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m);
    pose proof PreH2 as Hctx;
    unfold line_intersection_common_ctx_Z in Hctx;
    repeat first [ eassumption | progress (destruct Hctx as [? Hctx]) ].
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - rewrite PreH3, PreH4, PreH5.
    unfold rat_line_store_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_9 : line_intersection_impl_entail_wit_9.
Proof.
  right.
  intros.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    eapply (line_intersection_det_sub_call_ready_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m);
    pose proof PreH2 as Hctx;
    unfold line_intersection_common_ctx_Z in Hctx;
    repeat first [ eassumption | progress (destruct Hctx as [? Hctx]) ].
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - rewrite PreH3, PreH4, PreH5.
    unfold rat_line_store_Z.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n - 1 + (2 * m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (2 * m - 1 + (2 * m - 1) - 1) with (4 * m - 3) by lia.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_10 : line_intersection_impl_entail_wit_10.
Proof.
  left.
  intros.
  Exists ws_sub_tmp1_2 ws_sub_tmp2_2.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    exact PreH2.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    eapply (line_intersection_xdiv_call_ready_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m);
    pose proof PreH2 as Hctx;
    unfold line_intersection_common_ctx_Z in Hctx;
    repeat first [ eassumption | progress (destruct Hctx as [? Hctx]) ].
  - rewrite PreH3.
    expose_line_intersection_common_ctx.
    lazymatch goal with
    | Hout : out = _, Hx : out_x = _ |- context [out_x] =>
        pose proof (line_intersection_out_x_addr_Z ws out out_x Hout Hx) as Houtx;
        rewrite Houtx
    end.
    lazymatch goal with
    | H : tmp_x_pre = _ |- context [tmp_x_pre] => rewrite H
    end.
    unfold line_intersection_xdiv_frame_Z, poly_frac_div_call_frame_Z.
    unfold line_intersection_before_xdiv_Z, rat_line_store_Z.
    replace (2 * n - 1) with (n + n - 1) by lia.
    replace (2 * m - 1) with (m + m - 1) by lia.
    replace (n + n - 1 + (m + m - 1) - 1) with (2 * n + 2 * m - 3) by lia.
    replace (m + m - 1 + (m + m - 1) - 1) with (4 * m - 3) by lia.
    replace (2 * n + 2 * m - 3 + (4 * m - 3) - 1)
      with (2 * n + 6 * m - 7) by lia.
    replace (4 * m - 3 + (2 * n + 2 * m - 3) - 1)
      with (2 * n + 6 * m - 7) by lia.
    rewrite <- PreH4, <- PreH5.
    unfold line_det_num_Z, line_det_den_Z.
    sep_apply_l_atomic (rat_poly_store_Z_to_undef_Z
      tmp_mul1 tmp_mul1_num tmp_mul1_den
      (n + n - 1) (m + m - 1)
      (poly_frac_mul_num_Z la1_num lb2_num)
      (poly_frac_mul_den_Z la1_den lb2_den)).
    sep_apply_l_atomic (rat_poly_store_Z_to_undef_Z
      tmp_mul2 tmp_mul2_num tmp_mul2_den
      (n + n - 1) (m + m - 1)
      (poly_frac_mul_num_Z la2_num lb1_num)
      (poly_frac_mul_den_Z la2_den lb1_den)).
    lazymatch goal with
    | |- context [IntArray.full ?buf ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full buf k l)
    end.
    lazymatch goal with
    | |- context [IntArray.full ?buf ?k ?l] =>
        sep_apply_l_atomic (IntArray.full_to_undef_full buf k l)
    end.
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_11 : line_intersection_impl_entail_wit_11.
Proof.
  left.
  intros.
  Exists ws_sub_tmp1_2 ws_sub_tmp2_2.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    exact PreH2.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    eapply (line_intersection_ydiv_call_ready_Z
      la1_num la1_den lb1_num lb1_den lc1_num lc1_den
      la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m);
    pose proof PreH2 as Hctx;
    unfold line_intersection_common_ctx_Z in Hctx;
    repeat first [ eassumption | progress (destruct Hctx as [? Hctx]) ].
  - expose_line_intersection_common_ctx.
    lazymatch goal with
    | Hout : out = _, Hy : out_y = _ |- context [out_y] =>
        pose proof (line_intersection_out_y_addr_Z ws out out_y Hout Hy) as Houty;
        rewrite Houty
    end.
    lazymatch goal with
    | Hout : out = _, Hx : out_x = _ |- context [out_x] =>
        pose proof (line_intersection_out_x_addr_Z ws out out_x Hout Hx) as Houtx;
        rewrite Houtx
    end.
    lazymatch goal with
    | H : tmp_y_pre = _ |- context [tmp_y_pre] => rewrite H
    end.
    lazymatch goal with
    | H : tmp_det = _ |- context [tmp_det] => rewrite H
    end.
    unfold line_intersection_ydiv_frame_Z, poly_frac_div_call_frame_Z.
    unfold line_intersection_before_ydiv_Z, rat_line_store_Z.
    unfold line_intersection_x_num_Z, line_intersection_x_den_Z.
    replace (2 * n + 2 * m - 3 + (4 * m - 3) - 1)
      with (2 * n + 6 * m - 7) by lia.
    replace (4 * m - 3 + (2 * n + 2 * m - 3) - 1)
      with (2 * n + 6 * m - 7) by lia.
    lazymatch goal with
    | H : tmp_x_pre = _ |- _ => rewrite <- H
    end.
    sep_apply_l_atomic (rat_poly_store_Z_to_undef_Z
      tmp_x_pre tmp_x_pre_num tmp_x_pre_den
      (2 * n + 2 * m - 3) (4 * m - 3)
      (line_x_pre_num_Z lb1_num lb1_den lc1_num lc1_den lb2_num lb2_den lc2_num lc2_den)
      (line_x_pre_den_Z lb1_num lb1_den lc1_num lc1_den lb2_num lb2_den lc2_num lc2_den)).
    sepcon_assoc_change.
    repeat cancel.
Qed.

Lemma proof_of_line_intersection_impl_entail_wit_12 : line_intersection_impl_entail_wit_12.
Proof.
  right.
  intros.
  Exists ws_sub_tmp1_2 ws_sub_tmp2_2.
  split_andp_right.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    solve_line_intersection_common_ctx_from_hyp.
  - apply derivable1s_coq_prop_r.
    prove_line_intersection_result_ok_from_ctx.
  - expose_line_intersection_common_ctx.
    lazymatch goal with
    | Hout : out = _, Hy : out_y = _ |- context [out_y] =>
        pose proof (line_intersection_out_y_addr_Z ws out out_y Hout Hy) as Houty;
        rewrite Houty
    end.
    lazymatch goal with
    | H : tmp_y_pre = _ |- context [tmp_y_pre] => rewrite H
    end.
    lazymatch goal with
    | H : tmp_det = _ |- context [tmp_det] => rewrite H
    end.
    lazymatch goal with
    | H : ws = _ |- _ => rewrite H
    end.
    lazymatch goal with
    | H : l1 = _ |- _ => rewrite H
    end.
    lazymatch goal with
    | H : l2 = _ |- _ => rewrite H
    end.
    replace (n + n - 1) with (2 * n - 1) by lia.
    replace (m + m - 1) with (2 * m - 1) by lia.
    replace (2 * n + 2 * m - 3 + (4 * m - 3) - 1)
      with (2 * n + 6 * m - 7) by lia.
    replace (4 * m - 3 + (2 * n + 2 * m - 3) - 1)
      with (2 * n + 6 * m - 7) by lia.
    unfold line_intersection_y_num_Z, line_intersection_y_den_Z.
    sep_apply_l_atomic (rat_poly_store_Z_to_undef_Z
      (&(ws_pre # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))
      tmp_y_pre_num tmp_y_pre_den
      (2 * n + 2 * m - 3) (4 * m - 3)
      (line_y_pre_num_Z la1_num la1_den lc1_num lc1_den la2_num la2_den lc2_num lc2_den)
      (line_y_pre_den_Z la1_num la1_den lc1_num lc1_den la2_num la2_den lc2_num lc2_den)).
    sep_apply_l_atomic (rat_poly_store_Z_to_undef_Z
      (&(ws_pre # "rat_line_intersection_workspace" ->ₛ "tmp_det"))
      tmp_det_num tmp_det_den
      (2 * n + 2 * m - 3) (4 * m - 3)
      (line_det_num_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den)
      (line_det_den_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den)).
    sepcon_assoc_change.
    repeat cancel.
Qed.
