Require Import Coq.ZArith.ZArith.
Require Import Coq.Strings.String.
From AUXLib Require Import int_auto Axioms Feq Idents VMap ListLib.
Require Import SetsClass.SetsClass.
Import SetsNotation.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_model.

Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Definition line_angle_tmpbuf_undef_Z
  (ws : addr)
  (out_det_num out_det_den out_dot_num out_dot_den : addr)
  (old_out_det_num_deg old_out_det_den_deg
   old_out_dot_num_deg old_out_dot_den_deg : Z)
  (sub_tmp1 sub_tmp2 : addr)
  (out_num_cap out_den_cap arr_cap : Z) : Assertion :=
  rat_poly_store_undef_Z
    (&(ws # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot"))
    out_dot_num out_dot_den
    old_out_dot_num_deg old_out_dot_den_deg
    out_num_cap out_den_cap **
  &(ws # "rat_line_angle_workspace" ->ₛ "sub_tmp1") # Ptr |-> sub_tmp1 **
  &(ws # "rat_line_angle_workspace" ->ₛ "sub_tmp2") # Ptr |-> sub_tmp2 **
  IntArray.undef_full sub_tmp1 arr_cap **
  IntArray.undef_full sub_tmp2 arr_cap.

(* Post-state frame for line_angle_impl.  wit_7 talks about the whole
   workspace, so packaging only rat_angle_store_Z is too low-level. *)
Definition line_angle_result_frame_Z
  (ws l1 l2 : addr)
  (out_det_num out_det_den out_dot_num out_dot_den : addr)
  (tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den : addr)
  (sub_tmp1 sub_tmp2 : addr)
  (a1_num a1_den b1_num b1_den c1_num c1_den : addr)
  (a2_num a2_den b2_num b2_den c2_num c2_den : addr)
  (n m : Z)
  (det_num det_den dot_num dot_den : list Z)
  (la1_num la1_den lb1_num lb1_den lc1_num lc1_den : list Z)
  (la2_num la2_den lb2_num lb2_den lc2_num lc2_den : list Z) : Assertion :=
  rat_angle_store_Z
    (&(ws # "rat_line_angle_workspace" ->ₛ "out"))
    out_det_num out_det_den out_dot_num out_dot_den
    (2 * n + 2 * m - 3) (4 * m - 3)
    (2 * n + 2 * m - 3) (4 * m - 3)
    det_num det_den dot_num dot_den **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_angle_workspace" ->ₛ "tmp_mul1"))
    tmp_mul1_num tmp_mul1_den
    (2 * n - 1) (2 * m - 1) (2 * n - 1) (2 * m - 1) **
  rat_poly_store_undef_Z
    (&(ws # "rat_line_angle_workspace" ->ₛ "tmp_mul2"))
    tmp_mul2_num tmp_mul2_den
    (2 * n - 1) (2 * m - 1) (2 * n - 1) (2 * m - 1) **
  &(ws # "rat_line_angle_workspace" ->ₛ "sub_tmp1") # Ptr |-> sub_tmp1 **
  &(ws # "rat_line_angle_workspace" ->ₛ "sub_tmp2") # Ptr |-> sub_tmp2 **
  IntArray.undef_full sub_tmp1 (2 * n + 2 * m - 3) **
  IntArray.undef_full sub_tmp2 (2 * n + 2 * m - 3) **
  rat_line_store_Z
    l1
    a1_num a1_den b1_num b1_den c1_num c1_den
    n m
    la1_num la1_den lb1_num lb1_den lc1_num lc1_den **
  rat_line_store_Z
    l2
    a2_num a2_den b2_num b2_den c2_num c2_den
    n m
    la2_num la2_den lb2_num lb2_den lc2_num lc2_den.
