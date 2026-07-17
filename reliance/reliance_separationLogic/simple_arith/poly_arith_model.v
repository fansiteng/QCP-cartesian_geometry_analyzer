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
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Export poly_arith_pure.
Import ListNotations.
Local Notation length := List.length.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Definition rat_poly_store_Z
  (p num_ptr den_ptr : addr)
  (num_deg den_deg : Z)
  (num den : list Z) : Assertion :=
  &(p # "rat_poly" ->ₛ "num") # Ptr |-> num_ptr **
  &(p # "rat_poly" ->ₛ "num_deg") # Int |-> num_deg **
  &(p # "rat_poly" ->ₛ "den") # Ptr |-> den_ptr **
  &(p # "rat_poly" ->ₛ "den_deg") # Int |-> den_deg **
  IntArray.full num_ptr num_deg num **
  IntArray.full den_ptr den_deg den.

Definition rat_poly_store_undef_Z
  (p num_ptr den_ptr : addr)
  (old_num_deg old_den_deg num_cap den_cap : Z) : Assertion :=
  &(p # "rat_poly" ->ₛ "num") # Ptr |-> num_ptr **
  &(p # "rat_poly" ->ₛ "num_deg") # Int |-> old_num_deg **
  &(p # "rat_poly" ->ₛ "den") # Ptr |-> den_ptr **
  &(p # "rat_poly" ->ₛ "den_deg") # Int |-> old_den_deg **
  IntArray.undef_full num_ptr num_cap **
  IntArray.undef_full den_ptr den_cap.

Definition rat_point_store_Z
  (p x_num_ptr x_den_ptr y_num_ptr y_den_ptr : addr)
  (x_num_deg x_den_deg y_num_deg y_den_deg : Z)
  (x_num x_den y_num y_den : list Z) : Assertion :=
  rat_poly_store_Z
    (&(p # "rat_point" ->ₛ "x"))
    x_num_ptr x_den_ptr x_num_deg x_den_deg x_num x_den **
  rat_poly_store_Z
    (&(p # "rat_point" ->ₛ "y"))
    y_num_ptr y_den_ptr y_num_deg y_den_deg y_num y_den.

Definition rat_point_store_undef_Z
  (p x_num_ptr x_den_ptr y_num_ptr y_den_ptr : addr)
  (old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg
   x_num_cap x_den_cap y_num_cap y_den_cap : Z) : Assertion :=
  rat_poly_store_undef_Z
    (&(p # "rat_point" ->ₛ "x"))
    x_num_ptr x_den_ptr
    old_x_num_deg old_x_den_deg x_num_cap x_den_cap **
  rat_poly_store_undef_Z
    (&(p # "rat_point" ->ₛ "y"))
    y_num_ptr y_den_ptr
    old_y_num_deg old_y_den_deg y_num_cap y_den_cap.

Definition rat_line_store_Z
  (p a_num_ptr a_den_ptr b_num_ptr b_den_ptr c_num_ptr c_den_ptr : addr)
  (n m : Z)
  (a_num a_den b_num b_den c_num c_den : list Z) : Assertion :=
  rat_poly_store_Z
    (&(p # "rat_line" ->ₛ "A"))
    a_num_ptr a_den_ptr n m a_num a_den **
  rat_poly_store_Z
    (&(p # "rat_line" ->ₛ "B"))
    b_num_ptr b_den_ptr n m b_num b_den **
  rat_poly_store_Z
    (&(p # "rat_line" ->ₛ "C"))
    c_num_ptr c_den_ptr n m c_num c_den.

Definition rat_angle_store_Z
  (p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr : addr)
  (det_num_deg det_den_deg dot_num_deg dot_den_deg : Z)
  (det_num det_den dot_num dot_den : list Z) : Assertion :=
  rat_poly_store_Z
    (&(p # "rat_angle" ->ₛ "det"))
    det_num_ptr det_den_ptr det_num_deg det_den_deg det_num det_den **
  rat_poly_store_Z
    (&(p # "rat_angle" ->ₛ "dot"))
    dot_num_ptr dot_den_ptr dot_num_deg dot_den_deg dot_num dot_den.

Definition rat_angle_store_undef_Z
  (p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr : addr)
  (old_det_num_deg old_det_den_deg old_dot_num_deg old_dot_den_deg
   det_num_cap det_den_cap dot_num_cap dot_den_cap : Z) : Assertion :=
  rat_poly_store_undef_Z
    (&(p # "rat_angle" ->ₛ "det"))
    det_num_ptr det_den_ptr
    old_det_num_deg old_det_den_deg det_num_cap det_den_cap **
  rat_poly_store_undef_Z
    (&(p # "rat_angle" ->ₛ "dot"))
    dot_num_ptr dot_den_ptr
    old_dot_num_deg old_dot_den_deg dot_num_cap dot_den_cap.

Definition rat_poly_pair_wf_Z
  (a_num a_den b_num b_den : list Z) (n m : Z) : Prop :=
  rat_poly_wf_Z a_num a_den n m /\
  rat_poly_wf_Z b_num b_den n m.

Definition rat_angle_wf_Z
  (det_num det_den dot_num dot_den : list Z) (n m : Z) : Prop :=
  rat_poly_wf_Z det_num det_den n m /\
  rat_poly_wf_Z dot_num dot_den n m.

Definition rat_line_wf_Z
  (a_num a_den b_num b_den c_num c_den : list Z) (n m : Z) : Prop :=
  rat_poly_wf_Z a_num a_den n m /\
  rat_poly_wf_Z b_num b_den n m /\
  rat_poly_wf_Z c_num c_den n m.

Definition line_intersection_dims_ok_Z (n m : Z) : Prop :=
  1 <= n /\
  1 <= m /\
  2 * n - 1 < INT_MAX /\
  2 * m - 1 < INT_MAX /\
  2 * n + 2 * m - 3 < INT_MAX /\
  4 * m - 3 < INT_MAX /\
  2 * n + 6 * m - 7 < INT_MAX.

Definition line_angle_dims_ok_Z (n m : Z) : Prop :=
  1 <= n /\
  1 <= m /\
  2 * n - 1 < INT_MAX /\
  2 * m - 1 < INT_MAX /\
  2 * n + 2 * m - 3 < INT_MAX /\
  4 * m - 3 < INT_MAX.

Definition rat_poly_const_spec_R
  (num den : list Z) (c : Z) : Prop :=
  forall x : R, poly_eval_R num x = (IZR c * poly_eval_R den x)%R.

Definition rat_line_normalized_spec_R
  (a_num a_den b_num b_den : list Z) : Prop :=
  rat_poly_const_spec_R b_num b_den (-1) \/
  (rat_poly_const_spec_R b_num b_den 0 /\
   rat_poly_const_spec_R a_num a_den 1).

Definition rat_poly_value_R
  (num den : list Z) (t : R) : R :=
  (poly_eval_R num t / poly_eval_R den t)%R.

