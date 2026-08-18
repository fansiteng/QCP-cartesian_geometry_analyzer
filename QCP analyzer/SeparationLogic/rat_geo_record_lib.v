Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Reals.Reals.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_model poly_arith_geometry.
Require Export SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_extra_lib.
Require Export SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_frame_lib.
Require Export SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.ellipse_frame_lib.

Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.

Record rat_frac_val := mk_rat_frac_val {
  rfv_num : list Z;
  rfv_den : list Z;
  rfv_num_deg : Z;
  rfv_den_deg : Z
}.

Definition rat_frac_wf_Z (f : rat_frac_val) : Prop :=
  rat_poly_wf_Z (rfv_num f) (rfv_den f) (rfv_num_deg f) (rfv_den_deg f).

Definition rat_frac_eval_val_R (f : rat_frac_val) (x : R) : R :=
  rat_frac_eval_R (rfv_num f) (rfv_den f) x.

Definition rat_frac_defined_val_R (f : rat_frac_val) (x : R) : Prop :=
  rat_frac_defined_R (rfv_num f) (rfv_den f) x.

Definition rat_frac_store_at_Z
  (p num_ptr den_ptr : addr) (f : rat_frac_val) : Assertion :=
  rat_poly_store_Z
    p num_ptr den_ptr
    (rfv_num_deg f) (rfv_den_deg f)
    (rfv_num f) (rfv_den f).

Definition rat_frac_store_exists_Z (p : addr) (f : rat_frac_val) : Assertion :=
  EX num_ptr : addr, EX den_ptr : addr,
    rat_frac_store_at_Z p num_ptr den_ptr f.

Definition rat_frac_undef_at_Z
  (p num_ptr den_ptr : addr)
  (old_num_deg old_den_deg num_cap den_cap : Z) : Assertion :=
  rat_poly_store_undef_Z
    p num_ptr den_ptr old_num_deg old_den_deg num_cap den_cap.

Definition rat_frac_add_val (a b : rat_frac_val) : rat_frac_val :=
  mk_rat_frac_val
    (rat_poly_add_general_num_Z
       (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b))
    (rat_poly_add_general_den_Z
       (rfv_den a) (rfv_den b) (rfv_den_deg a) (rfv_den_deg b))
    (rat_poly_add_general_num_deg_Z
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b))
    (rat_poly_add_general_den_deg_Z
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b)).

Definition rat_frac_add_call_frame_fields_Z
  (op out lhs rhs : addr)
  (a_num a_den b_num b_den : list Z)
  (an am bn bm outn outm : Z) : Assertion :=
  “ rat_poly_add_general_call_ready_Z a_num a_den b_num b_den an am bn bm ” &&
  rat_poly_store_value_exists_Z lhs an am a_num a_den **
  rat_poly_store_value_exists_Z rhs bn bm b_num b_den **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    op
    (rat_poly_general_num_deg_Z an bn)
    (rat_poly_general_den_deg_Z am bm)
    outn **
  rat_poly_undef_exists_Z out outn outm.

Definition rat_frac_mul_call_frame_fields_Z
  (op out lhs rhs : addr)
  (a_num a_den b_num b_den : list Z)
  (an am bn bm outn outm : Z) : Assertion :=
  “ rat_poly_mul_general_call_ready_Z a_num a_den b_num b_den an am bn bm ” &&
  rat_poly_store_value_exists_Z lhs an am a_num a_den **
  rat_poly_store_value_exists_Z rhs bn bm b_num b_den **
  rat_poly_binary_workspace_core_undef_exists_Z
    op
    (rat_poly_general_num_deg_Z an bn)
    (rat_poly_general_den_deg_Z am bm) **
  rat_poly_undef_exists_Z out outn outm.

Definition rat_frac_sub_val (a b : rat_frac_val) : rat_frac_val :=
  mk_rat_frac_val
    (rat_poly_sub_general_num_Z
       (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b))
    (rat_poly_sub_general_den_Z
       (rfv_den a) (rfv_den b) (rfv_den_deg a) (rfv_den_deg b))
    (rat_poly_sub_general_num_deg_Z
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b))
    (rat_poly_sub_general_den_deg_Z
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b)).

Definition rat_frac_mul_val (a b : rat_frac_val) : rat_frac_val :=
  mk_rat_frac_val
    (rat_poly_mul_general_num_Z
       (rfv_num a) (rfv_num b) (rfv_num_deg a) (rfv_num_deg b))
    (rat_poly_mul_general_den_Z
       (rfv_den a) (rfv_den b) (rfv_den_deg a) (rfv_den_deg b))
    (rat_poly_mul_general_num_deg_Z
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b))
    (rat_poly_mul_general_den_deg_Z
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b)).

Definition rat_frac_square_val (a : rat_frac_val) : rat_frac_val :=
  mk_rat_frac_val
    (rat_poly_mul_general_num_Z
       (rfv_num a) (rfv_num a) (rfv_num_deg a) (rfv_num_deg a))
    (rat_poly_mul_general_den_Z
       (rfv_den a) (rfv_den a) (rfv_den_deg a) (rfv_den_deg a))
    (rat_poly_square_general_num_deg_Z (rfv_num_deg a) (rfv_den_deg a))
    (rat_poly_square_general_den_deg_Z (rfv_num_deg a) (rfv_den_deg a)).

Definition rat_frac_div_val (a b : rat_frac_val) : rat_frac_val :=
  mk_rat_frac_val
    (rat_poly_div_general_num_Z
       (rfv_num a) (rfv_den b)
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b))
    (rat_poly_div_general_den_Z
       (rfv_den a) (rfv_num b)
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b))
    (rat_poly_div_general_num_deg_Z
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b))
    (rat_poly_div_general_den_deg_Z
       (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b)).

Definition rat_frac_add_call_ready_Z (a b : rat_frac_val) : Prop :=
  rat_poly_add_general_call_ready_Z
    (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
    (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b).

Definition rat_frac_sub_call_ready_Z (a b : rat_frac_val) : Prop :=
  rat_poly_sub_general_call_ready_Z
    (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
    (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b).

Definition rat_frac_mul_call_ready_Z (a b : rat_frac_val) : Prop :=
  rat_poly_mul_general_call_ready_Z
    (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
    (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b).

Definition rat_frac_square_call_ready_Z (a : rat_frac_val) : Prop :=
  rat_poly_square_general_call_ready_Z
    (rfv_num a) (rfv_den a) (rfv_num_deg a) (rfv_den_deg a).

Definition rat_frac_div_call_ready_Z (a b : rat_frac_val) : Prop :=
  rat_poly_div_general_call_ready_Z
    (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
    (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b).

Definition rat_frac_add_spec_R (a b out : rat_frac_val) : Prop :=
  rat_poly_add_general_spec_R
    (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
    (rfv_num out) (rfv_den out)
    (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b).

Definition rat_frac_sub_spec_R (a b out : rat_frac_val) : Prop :=
  rat_poly_sub_general_spec_R
    (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
    (rfv_num out) (rfv_den out)
    (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b).

Definition rat_frac_mul_spec_R (a b out : rat_frac_val) : Prop :=
  rat_poly_mul_general_spec_R
    (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
    (rfv_num out) (rfv_den out)
    (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b).

Definition rat_frac_square_spec_R (a out : rat_frac_val) : Prop :=
  rat_poly_square_general_spec_R
    (rfv_num a) (rfv_den a) (rfv_num out) (rfv_den out)
    (rfv_num_deg a) (rfv_den_deg a).

Definition rat_frac_div_spec_R (a b out : rat_frac_val) : Prop :=
  rat_poly_div_general_spec_R
    (rfv_num a) (rfv_den a) (rfv_num b) (rfv_den b)
    (rfv_num out) (rfv_den out)
    (rfv_num_deg a) (rfv_den_deg a) (rfv_num_deg b) (rfv_den_deg b).

Lemma rat_frac_add_eval_val_R :
  forall a b out x,
    rat_frac_add_spec_R a b out ->
    rat_frac_defined_val_R a x ->
    rat_frac_defined_val_R b x ->
    rat_frac_eval_val_R out x =
      (rat_frac_eval_val_R a x + rat_frac_eval_val_R b x)%R.
Proof.
  intros a b out x Hspec Ha Hb.
  unfold rat_frac_add_spec_R in Hspec.
  unfold rat_frac_eval_val_R, rat_frac_defined_val_R in *.
  eapply rat_poly_add_general_eval_R; eauto.
Qed.

Lemma rat_frac_sub_eval_val_R :
  forall a b out x,
    rat_frac_sub_spec_R a b out ->
    rat_frac_defined_val_R a x ->
    rat_frac_defined_val_R b x ->
    rat_frac_eval_val_R out x =
      (rat_frac_eval_val_R a x - rat_frac_eval_val_R b x)%R.
Proof.
  intros a b out x Hspec Ha Hb.
  unfold rat_frac_sub_spec_R in Hspec.
  unfold rat_frac_eval_val_R, rat_frac_defined_val_R in *.
  eapply rat_poly_sub_general_eval_R; eauto.
Qed.

Lemma rat_frac_mul_eval_val_R :
  forall a b out x,
    rat_frac_mul_spec_R a b out ->
    rat_frac_defined_val_R a x ->
    rat_frac_defined_val_R b x ->
    rat_frac_eval_val_R out x =
      (rat_frac_eval_val_R a x * rat_frac_eval_val_R b x)%R.
Proof.
  intros a b out x Hspec Ha Hb.
  unfold rat_frac_mul_spec_R in Hspec.
  unfold rat_frac_eval_val_R, rat_frac_defined_val_R in *.
  eapply rat_poly_mul_general_eval_R; eauto.
Qed.

Lemma rat_frac_square_eval_val_R :
  forall a out x,
    rat_frac_square_spec_R a out ->
    rat_frac_defined_val_R a x ->
    rat_frac_eval_val_R out x =
      (rat_frac_eval_val_R a x * rat_frac_eval_val_R a x)%R.
Proof.
  intros a out x Hspec Ha.
  unfold rat_frac_square_spec_R in Hspec.
  unfold rat_frac_eval_val_R, rat_frac_defined_val_R in *.
  eapply rat_poly_square_general_eval_R; eauto.
Qed.

Lemma rat_frac_div_eval_val_R :
  forall a b out x,
    rat_frac_div_spec_R a b out ->
    rat_frac_defined_val_R a x ->
    rat_frac_defined_val_R b x ->
    poly_eval_R (rfv_num b) x <> 0%R ->
    rat_frac_eval_val_R out x =
      (rat_frac_eval_val_R a x / rat_frac_eval_val_R b x)%R.
Proof.
  intros a b out x Hspec Ha Hb Hbn.
  unfold rat_frac_div_spec_R in Hspec.
  unfold rat_frac_eval_val_R, rat_frac_defined_val_R in *.
  eapply rat_poly_div_general_eval_R; eauto.
Qed.

Record rat_point_val := mk_rat_point_val {
  rpv_x : rat_frac_val;
  rpv_y : rat_frac_val
}.

Definition rat_point_store_at_Z
  (p x_num_ptr x_den_ptr y_num_ptr y_den_ptr : addr)
  (q : rat_point_val) : Assertion :=
  rat_point_store_Z
    p x_num_ptr x_den_ptr y_num_ptr y_den_ptr
    (rfv_num_deg (rpv_x q)) (rfv_den_deg (rpv_x q))
    (rfv_num_deg (rpv_y q)) (rfv_den_deg (rpv_y q))
    (rfv_num (rpv_x q)) (rfv_den (rpv_x q))
    (rfv_num (rpv_y q)) (rfv_den (rpv_y q)).

Definition rat_point_store_exists_Z (p : addr) (q : rat_point_val) : Assertion :=
  EX x_num_ptr : addr, EX x_den_ptr : addr,
  EX y_num_ptr : addr, EX y_den_ptr : addr,
    rat_point_store_at_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr q.

Record rat_line_val := mk_rat_line_val {
  rlv_A : rat_frac_val;
  rlv_B : rat_frac_val;
  rlv_C : rat_frac_val
}.

Definition rat_line_store_at_Z
  (p a_num_ptr a_den_ptr b_num_ptr b_den_ptr c_num_ptr c_den_ptr : addr)
  (l : rat_line_val) : Assertion :=
  rat_frac_store_at_Z (&(p # "rat_line" ->ₛ "A")) a_num_ptr a_den_ptr (rlv_A l) **
  rat_frac_store_at_Z (&(p # "rat_line" ->ₛ "B")) b_num_ptr b_den_ptr (rlv_B l) **
  rat_frac_store_at_Z (&(p # "rat_line" ->ₛ "C")) c_num_ptr c_den_ptr (rlv_C l).

Definition rat_line_store_exists_Z (p : addr) (l : rat_line_val) : Assertion :=
  EX a_num_ptr : addr, EX a_den_ptr : addr,
  EX b_num_ptr : addr, EX b_den_ptr : addr,
  EX c_num_ptr : addr, EX c_den_ptr : addr,
    rat_line_store_at_Z
      p a_num_ptr a_den_ptr b_num_ptr b_den_ptr c_num_ptr c_den_ptr l.

Definition rat_line_point_spec_val_R (l : rat_line_val) (p : rat_point_val) : Prop :=
  rat_line_point_spec_R
    (rfv_num (rlv_A l)) (rfv_den (rlv_A l))
    (rfv_num (rlv_B l)) (rfv_den (rlv_B l))
    (rfv_num (rlv_C l)) (rfv_den (rlv_C l))
    (rfv_num (rpv_x p)) (rfv_den (rpv_x p))
    (rfv_num (rpv_y p)) (rfv_den (rpv_y p)).

Record rat_angle_val := mk_rat_angle_val {
  rav_det : rat_frac_val;
  rav_dot : rat_frac_val
}.

Definition rat_angle_store_at_Z
  (p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr : addr)
  (a : rat_angle_val) : Assertion :=
  rat_angle_store_Z
    p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr
    (rfv_num_deg (rav_det a)) (rfv_den_deg (rav_det a))
    (rfv_num_deg (rav_dot a)) (rfv_den_deg (rav_dot a))
    (rfv_num (rav_det a)) (rfv_den (rav_det a))
    (rfv_num (rav_dot a)) (rfv_den (rav_dot a)).

Definition rat_angle_store_exists_Z (p : addr) (a : rat_angle_val) : Assertion :=
  EX det_num_ptr : addr, EX det_den_ptr : addr,
  EX dot_num_ptr : addr, EX dot_den_ptr : addr,
    rat_angle_store_at_Z p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr a.

Definition rat_angle_tan_val (a : rat_angle_val) : rat_frac_val :=
  rat_frac_div_val (rav_det a) (rav_dot a).

Record rat_conic_val := mk_rat_conic_val {
  rcv_A : rat_frac_val;
  rcv_B : rat_frac_val;
  rcv_C : rat_frac_val;
  rcv_D : rat_frac_val;
  rcv_E : rat_frac_val;
  rcv_F : rat_frac_val
}.

Definition rat_conic_store_at_Z
  (p A_num_ptr A_den_ptr B_num_ptr B_den_ptr C_num_ptr C_den_ptr
     D_num_ptr D_den_ptr E_num_ptr E_den_ptr F_num_ptr F_den_ptr : addr)
  (c : rat_conic_val) : Assertion :=
  rat_frac_store_at_Z (&(p # "rat_conic" ->ₛ "A")) A_num_ptr A_den_ptr (rcv_A c) **
  rat_frac_store_at_Z (&(p # "rat_conic" ->ₛ "B")) B_num_ptr B_den_ptr (rcv_B c) **
  rat_frac_store_at_Z (&(p # "rat_conic" ->ₛ "C")) C_num_ptr C_den_ptr (rcv_C c) **
  rat_frac_store_at_Z (&(p # "rat_conic" ->ₛ "D")) D_num_ptr D_den_ptr (rcv_D c) **
  rat_frac_store_at_Z (&(p # "rat_conic" ->ₛ "E")) E_num_ptr E_den_ptr (rcv_E c) **
  rat_frac_store_at_Z (&(p # "rat_conic" ->ₛ "F")) F_num_ptr F_den_ptr (rcv_F c).

Definition rat_conic_eval_val_R (c : rat_conic_val) (x X Y : R) : R :=
  rat_conic_eval_R
    (rfv_num (rcv_A c)) (rfv_den (rcv_A c))
    (rfv_num (rcv_B c)) (rfv_den (rcv_B c))
    (rfv_num (rcv_C c)) (rfv_den (rcv_C c))
    (rfv_num (rcv_D c)) (rfv_den (rcv_D c))
    (rfv_num (rcv_E c)) (rfv_den (rcv_E c))
    (rfv_num (rcv_F c)) (rfv_den (rcv_F c))
    x X Y.

Definition rat_conic_point_spec_val_R (c : rat_conic_val) (p : rat_point_val) : Prop :=
  rat_conic_point_spec_R
    (rfv_num (rcv_A c)) (rfv_den (rcv_A c))
    (rfv_num (rcv_B c)) (rfv_den (rcv_B c))
    (rfv_num (rcv_C c)) (rfv_den (rcv_C c))
    (rfv_num (rcv_D c)) (rfv_den (rcv_D c))
    (rfv_num (rcv_E c)) (rfv_den (rcv_E c))
    (rfv_num (rcv_F c)) (rfv_den (rcv_F c))
    (rfv_num (rpv_x p)) (rfv_den (rpv_x p))
    (rfv_num (rpv_y p)) (rfv_den (rpv_y p)).

Record rat_ellipse_val := mk_rat_ellipse_val {
  rev_center : rat_point_val;
  rev_real_scale : rat_frac_val;
  rev_imag_scale : rat_frac_val;
  rev_dir_x : rat_frac_val;
  rev_dir_y : rat_frac_val
}.

Definition rev_center_x (e : rat_ellipse_val) : rat_frac_val := rpv_x (rev_center e).
Definition rev_center_y (e : rat_ellipse_val) : rat_frac_val := rpv_y (rev_center e).

Definition rat_ellipse_store_at_Z
  (p center_x_num_ptr center_x_den_ptr center_y_num_ptr center_y_den_ptr
     real_num_ptr real_den_ptr imag_num_ptr imag_den_ptr
     dir_x_num_ptr dir_x_den_ptr dir_y_num_ptr dir_y_den_ptr : addr)
  (e : rat_ellipse_val) : Assertion :=
  rat_point_store_at_Z
    (&(p # "rat_ellipse" ->ₛ "center"))
    center_x_num_ptr center_x_den_ptr center_y_num_ptr center_y_den_ptr
    (rev_center e) **
  rat_frac_store_at_Z
    (&(p # "rat_ellipse" ->ₛ "real_scale"))
    real_num_ptr real_den_ptr (rev_real_scale e) **
  rat_frac_store_at_Z
    (&(p # "rat_ellipse" ->ₛ "imag_scale"))
    imag_num_ptr imag_den_ptr (rev_imag_scale e) **
  rat_frac_store_at_Z
    (&(p # "rat_ellipse" ->ₛ "dir_x"))
    dir_x_num_ptr dir_x_den_ptr (rev_dir_x e) **
  rat_frac_store_at_Z
    (&(p # "rat_ellipse" ->ₛ "dir_y"))
    dir_y_num_ptr dir_y_den_ptr (rev_dir_y e).

Definition rat_ellipse_param_point_val
  (e : rat_ellipse_val)
  (one two t : rat_frac_val) (n m : Z) : rat_point_val :=
  mk_rat_point_val
    (mk_rat_frac_val
       (ellipse_out_x_num_Z
          (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
          (rfv_num one) (rfv_den one) (rfv_num two) (rfv_den two)
          (rfv_num t) (rfv_den t)
          (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
          (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e))
          (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
          (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
          n m)
       (ellipse_out_x_den_Z
          (rfv_den (rev_center_x e))
          (rfv_den one) (rfv_den two) (rfv_den t) (rfv_num one) (rfv_num t)
          (rfv_den (rev_real_scale e)) (rfv_den (rev_imag_scale e))
          (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_y e))
          n m)
       (ellipse_out_num_deg_Z n m)
       (ellipse_out_den_deg_Z n m))
    (mk_rat_frac_val
       (ellipse_out_y_num_Z
          (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
          (rfv_num one) (rfv_den one) (rfv_num two) (rfv_den two)
          (rfv_num t) (rfv_den t)
          (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
          (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e))
          (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
          (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
          n m)
       (ellipse_out_y_den_Z
          (rfv_den (rev_center_y e))
          (rfv_den one) (rfv_den two) (rfv_den t) (rfv_num one) (rfv_num t)
          (rfv_den (rev_real_scale e)) (rfv_den (rev_imag_scale e))
          (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_y e))
          n m)
       (ellipse_out_num_deg_Z n m)
       (ellipse_out_den_deg_Z n m)).

Definition rat_ellipse_param_point_spec_val_R
  (out : rat_point_val) (e : rat_ellipse_val)
  (one two t : rat_frac_val) (n m : Z) : Prop :=
  rat_ellipse_param_point_spec_R
    (rfv_num (rpv_x out)) (rfv_den (rpv_x out))
    (rfv_num (rpv_y out)) (rfv_den (rpv_y out))
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (rfv_num one) (rfv_den one)
    (rfv_num two) (rfv_den two)
    (rfv_num t) (rfv_den t)
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
    (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e))
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    n m.

Definition rat_poly_one_spec_val_R (one : rat_frac_val) : Prop :=
  rat_poly_one_spec_R (rfv_num one) (rfv_den one).

Definition rat_poly_two_spec_val_R (two : rat_frac_val) : Prop :=
  rat_poly_two_spec_R (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_constants_spec_val_R
  (one two : rat_frac_val) : Prop :=
  rat_ellipse_param_constants_spec_R
    (rfv_num one) (rfv_den one) (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_call_ready_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Prop :=
  rat_ellipse_param_call_ready_Z
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (rfv_num one) (rfv_den one)
    (rfv_num two) (rfv_den two)
    (rfv_num t) (rfv_den t)
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
    (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e))
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    n m.

Definition rat_ellipse_param_call_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_ellipse_param_call_frame_Z
    ws e_ptr t_ptr one_ptr two_ptr
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (rfv_num one) (rfv_den one)
    (rfv_num two) (rfv_den two)
    (rfv_num t) (rfv_den t)
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
    (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e))
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    n m.

Definition rat_ellipse_param_after_t2_ready_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Prop :=
  rat_ellipse_param_after_t2_ready_Z
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (rfv_num one) (rfv_den one)
    (rfv_num two) (rfv_den two)
    (rfv_num t) (rfv_den t)
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
    (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e))
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    n m.

Definition rat_ellipse_param_div_ready_val_Z
  (one two t : rat_frac_val) (n m : Z) : Prop :=
  rat_poly_div_general_call_ready_Z
    (ellipse_one_minus_t2_num_Z (rfv_num one) (rfv_den one) (rfv_num t) (rfv_den t) n m)
    (ellipse_one_minus_t2_den_Z (rfv_den one) (rfv_den t) n m)
    (ellipse_one_plus_t2_num_Z (rfv_num one) (rfv_den one) (rfv_num t) (rfv_den t) n m)
    (ellipse_one_plus_t2_den_Z (rfv_den one) (rfv_den t) n m)
    (rat_poly_sub_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_sub_general_den_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m) /\
  rat_poly_div_general_call_ready_Z
    (ellipse_two_t_num_Z (rfv_num two) (rfv_num t) n)
    (ellipse_two_t_den_Z (rfv_den two) (rfv_den t) m)
    (ellipse_one_plus_t2_num_Z (rfv_num one) (rfv_den one) (rfv_num t) (rfv_den t) n m)
    (ellipse_one_plus_t2_den_Z (rfv_den one) (rfv_den t) n m)
    (ellipse_two_t_num_deg_Z n)
    (ellipse_two_t_den_deg_Z m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m).

Definition rat_ellipse_param_after_t2_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "two_t"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_two_t"))
    (rat_poly_general_num_deg_Z n n)
    (rat_poly_general_den_deg_Z m m) **
  rat_ellipse_param_after_t2_workspace_Z
    ws (rfv_num t) (rfv_den t) n m **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z
    t_ptr n m (rfv_num t) (rfv_den t) **
  rat_poly_store_value_exists_Z
    one_ptr n m (rfv_num one) (rfv_den one) **
  rat_poly_store_value_exists_Z
    two_ptr n m (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_after_addsub_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "two_t"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_two_t"))
    (rat_poly_general_num_deg_Z n n)
    (rat_poly_general_den_deg_Z m m) **
  rat_ellipse_param_after_addsub_workspace_Z
    ws (rfv_num one) (rfv_den one) (rfv_num t) (rfv_den t) n m **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z
    t_ptr n m (rfv_num t) (rfv_den t) **
  rat_poly_store_value_exists_Z
    one_ptr n m (rfv_num one) (rfv_den one) **
  rat_poly_store_value_exists_Z
    two_ptr n m (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_after_div_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "alpha"))
    (ellipse_alpha_num_deg_Z n m) (ellipse_alpha_den_deg_Z n m)
    (ellipse_alpha_num_Z (rfv_num one) (rfv_den one) (rfv_num t) (rfv_den t) n m)
    (ellipse_alpha_den_Z (rfv_den one) (rfv_den t) (rfv_num one) (rfv_num t) n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "beta"))
    (ellipse_beta_num_deg_Z n m) (ellipse_beta_den_deg_Z n m)
    (ellipse_beta_num_Z (rfv_num two) (rfv_den two) (rfv_num t) (rfv_den t)
       (rfv_num one) (rfv_den one) n m)
    (ellipse_beta_den_Z (rfv_den two) (rfv_den t)
       (rfv_num one) (rfv_den one) (rfv_num t) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_alpha"))
    (rat_poly_mul_general_num_deg_Z
       (ellipse_alpha_num_deg_Z n m) (ellipse_alpha_den_deg_Z n m) n m)
    (rat_poly_mul_general_den_deg_Z
       (ellipse_alpha_num_deg_Z n m) (ellipse_alpha_den_deg_Z n m) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_beta"))
    (rat_poly_mul_general_num_deg_Z
       (ellipse_beta_num_deg_Z n m) (ellipse_beta_den_deg_Z n m) n m)
    (rat_poly_mul_general_den_deg_Z
       (ellipse_beta_num_deg_Z n m) (ellipse_beta_den_deg_Z n m) n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_real_alpha"))
    (rat_poly_general_num_deg_Z (ellipse_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_imag_beta"))
    (rat_poly_general_num_deg_Z (ellipse_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_beta_den_deg_Z n m) m) **
  rat_ellipse_param_after_mul_two_t_tail_Z ws n m **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z
    t_ptr n m (rfv_num t) (rfv_den t) **
  rat_poly_store_value_exists_Z
    one_ptr n m (rfv_num one) (rfv_den one) **
  rat_poly_store_value_exists_Z
    two_ptr n m (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_after_realimag_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_alpha"))
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m)
    (ellipse_real_alpha_num_Z (rfv_num one) (rfv_den one)
       (rfv_num t) (rfv_den t) (rfv_num (rev_real_scale e)) n m)
    (ellipse_real_alpha_den_Z (rfv_den one) (rfv_den t)
       (rfv_num one) (rfv_num t) (rfv_den (rev_real_scale e)) n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_beta"))
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m)
    (ellipse_imag_beta_num_Z (rfv_num two) (rfv_den two)
       (rfv_num t) (rfv_den t) (rfv_num one) (rfv_den one)
       (rfv_num (rev_imag_scale e)) n m)
    (ellipse_imag_beta_den_Z (rfv_den two) (rfv_den t)
       (rfv_num one) (rfv_den one) (rfv_num t)
       (rfv_den (rev_imag_scale e)) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_x"))
    (rat_poly_mul_general_num_deg_Z
       (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m)
    (rat_poly_mul_general_den_deg_Z
       (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_x"))
    (rat_poly_mul_general_num_deg_Z
       (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m)
    (rat_poly_mul_general_den_deg_Z
       (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_real_x"))
    (rat_poly_general_num_deg_Z (ellipse_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_imag_x"))
    (rat_poly_general_num_deg_Z (ellipse_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_imag_beta_den_deg_Z n m) m) **
  rat_ellipse_param_after_mul_two_t_tail_Z ws n m **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z
    t_ptr n m (rfv_num t) (rfv_den t) **
  rat_poly_store_value_exists_Z
    one_ptr n m (rfv_num one) (rfv_den one) **
  rat_poly_store_value_exists_Z
    two_ptr n m (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_after_xmul_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_alpha"))
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m)
    (ellipse_real_alpha_num_Z (rfv_num one) (rfv_den one)
       (rfv_num t) (rfv_den t) (rfv_num (rev_real_scale e)) n m)
    (ellipse_real_alpha_den_Z (rfv_den one) (rfv_den t)
       (rfv_num one) (rfv_num t) (rfv_den (rev_real_scale e)) n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_beta"))
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m)
    (ellipse_imag_beta_num_Z (rfv_num two) (rfv_den two)
       (rfv_num t) (rfv_den t) (rfv_num one) (rfv_den one)
       (rfv_num (rev_imag_scale e)) n m)
    (ellipse_imag_beta_den_Z (rfv_den two) (rfv_den t)
       (rfv_num one) (rfv_den one) (rfv_num t)
       (rfv_den (rev_imag_scale e)) n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_x"))
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
    (ellipse_real_coord_num_Z (rfv_num one) (rfv_den one)
       (rfv_num t) (rfv_den t) (rfv_num (rev_real_scale e))
       (rfv_num (rev_dir_x e)) n m)
    (ellipse_real_coord_den_Z (rfv_den one) (rfv_den t)
       (rfv_num one) (rfv_num t) (rfv_den (rev_real_scale e))
       (rfv_den (rev_dir_x e)) n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_x"))
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m)
    (ellipse_imag_coord_num_Z (rfv_num two) (rfv_den two)
       (rfv_num t) (rfv_den t) (rfv_num one) (rfv_den one)
       (rfv_num (rev_imag_scale e)) (rfv_num (rev_dir_y e)) n m)
    (ellipse_imag_coord_den_Z (rfv_den two) (rfv_den t)
       (rfv_num one) (rfv_den one) (rfv_num t)
       (rfv_den (rev_imag_scale e)) (rfv_den (rev_dir_y e)) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "x_shift"))
    (rat_poly_sub_general_num_deg_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m))
    (rat_poly_sub_general_den_deg_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_x_shift"))
    (rat_poly_general_num_deg_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_real_coord_den_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m))
    (rat_poly_sub_general_num_deg_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "x"))
    (rat_poly_add_general_num_deg_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_x"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)) **
  rat_ellipse_param_y_tail_Z ws n m **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z
    t_ptr n m (rfv_num t) (rfv_den t) **
  rat_poly_store_value_exists_Z
    one_ptr n m (rfv_num one) (rfv_den one) **
  rat_poly_store_value_exists_Z
    two_ptr n m (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_after_xshift_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_ellipse_param_y_tail_Z ws n m **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_alpha"))
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m)
    (ellipse_real_alpha_num_Z (rfv_num one) (rfv_den one)
       (rfv_num t) (rfv_den t) (rfv_num (rev_real_scale e)) n m)
    (ellipse_real_alpha_den_Z (rfv_den one) (rfv_den t)
       (rfv_num one) (rfv_num t) (rfv_den (rev_real_scale e)) n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_beta"))
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m)
    (ellipse_imag_beta_num_Z (rfv_num two) (rfv_den two)
       (rfv_num t) (rfv_den t) (rfv_num one) (rfv_den one)
       (rfv_num (rev_imag_scale e)) n m)
    (ellipse_imag_beta_den_Z (rfv_den two) (rfv_den t)
       (rfv_num one) (rfv_den one) (rfv_num t)
       (rfv_den (rev_imag_scale e)) n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "x_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)
    (ellipse_x_shift_num_Z
       (rfv_num one) (rfv_den one) (rfv_num two) (rfv_den two)
       (rfv_num t) (rfv_den t) (rfv_num (rev_real_scale e))
       (rfv_den (rev_real_scale e)) (rfv_num (rev_imag_scale e))
       (rfv_den (rev_imag_scale e)) (rfv_num (rev_dir_x e))
       (rfv_den (rev_dir_x e)) (rfv_num (rev_dir_y e))
       (rfv_den (rev_dir_y e)) n m)
    (ellipse_x_shift_den_Z
       (rfv_den one) (rfv_den two) (rfv_den t) (rfv_num one)
       (rfv_num t) (rfv_den (rev_real_scale e))
       (rfv_den (rev_imag_scale e)) (rfv_den (rev_dir_x e))
       (rfv_den (rev_dir_y e)) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "x"))
    (rat_poly_add_general_num_deg_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_x"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z
    t_ptr n m (rfv_num t) (rfv_den t) **
  rat_poly_store_value_exists_Z
    one_ptr n m (rfv_num one) (rfv_den one) **
  rat_poly_store_value_exists_Z
    two_ptr n m (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_after_outx_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "x"))
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m)
    (ellipse_out_x_num_Z
       (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
       (rfv_num one) (rfv_den one) (rfv_num two) (rfv_den two)
       (rfv_num t) (rfv_den t) (rfv_num (rev_real_scale e))
       (rfv_den (rev_real_scale e)) (rfv_num (rev_imag_scale e))
       (rfv_den (rev_imag_scale e)) (rfv_num (rev_dir_x e))
       (rfv_den (rev_dir_x e)) (rfv_num (rev_dir_y e))
       (rfv_den (rev_dir_y e)) n m)
    (ellipse_out_x_den_Z
       (rfv_den (rev_center_x e)) (rfv_den one) (rfv_den two)
       (rfv_den t) (rfv_num one) (rfv_num t)
       (rfv_den (rev_real_scale e)) (rfv_den (rev_imag_scale e))
       (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_y e)) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "y"))
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_y"))
    (rat_poly_mul_general_num_deg_Z
       (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m)
    (rat_poly_mul_general_den_deg_Z
       (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_y"))
    (rat_poly_mul_general_num_deg_Z
       (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m)
    (rat_poly_mul_general_den_deg_Z
       (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "y_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_real_y"))
    (rat_poly_general_num_deg_Z (ellipse_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_imag_y"))
    (rat_poly_general_num_deg_Z (ellipse_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_y_shift"))
    (rat_poly_general_num_deg_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_real_coord_den_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_alpha"))
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m)
    (ellipse_real_alpha_num_Z (rfv_num one) (rfv_den one)
       (rfv_num t) (rfv_den t) (rfv_num (rev_real_scale e)) n m)
    (ellipse_real_alpha_den_Z (rfv_den one) (rfv_den t)
       (rfv_num one) (rfv_num t) (rfv_den (rev_real_scale e)) n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_beta"))
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m)
    (ellipse_imag_beta_num_Z (rfv_num two) (rfv_den two)
       (rfv_num t) (rfv_den t) (rfv_num one) (rfv_den one)
       (rfv_num (rev_imag_scale e)) n m)
    (ellipse_imag_beta_den_Z (rfv_den two) (rfv_den t)
       (rfv_num one) (rfv_den one) (rfv_num t)
       (rfv_den (rev_imag_scale e)) n m) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z
    t_ptr n m (rfv_num t) (rfv_den t) **
  rat_poly_store_value_exists_Z
    one_ptr n m (rfv_num one) (rfv_den one) **
  rat_poly_store_value_exists_Z
    two_ptr n m (rfv_num two) (rfv_den two).

Definition ellipse_param_real_y_num_val_Z
  (e : rat_ellipse_val) (one t : rat_frac_val) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_real_alpha_num_Z
       (rfv_num one) (rfv_den one) (rfv_num t) (rfv_den t)
       (rfv_num (rev_real_scale e)) n m)
    (rfv_num (rev_dir_y e))
    (ellipse_real_alpha_num_deg_Z n m) n.

Definition ellipse_param_real_y_den_val_Z
  (e : rat_ellipse_val) (one t : rat_frac_val) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_real_alpha_den_Z
       (rfv_den one) (rfv_den t) (rfv_num one) (rfv_num t)
       (rfv_den (rev_real_scale e)) n m)
    (rfv_den (rev_dir_y e))
    (ellipse_real_alpha_den_deg_Z n m) m.

Definition ellipse_param_real_y_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_real_alpha_num_deg_Z n m)
    (ellipse_real_alpha_den_deg_Z n m) n m.

Definition ellipse_param_real_y_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_real_alpha_num_deg_Z n m)
    (ellipse_real_alpha_den_deg_Z n m) n m.

Definition ellipse_param_imag_y_num_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_imag_beta_num_Z
       (rfv_num two) (rfv_den two) (rfv_num t) (rfv_den t)
       (rfv_num one) (rfv_den one) (rfv_num (rev_imag_scale e)) n m)
    (rfv_num (rev_dir_x e))
    (ellipse_imag_beta_num_deg_Z n m) n.

Definition ellipse_param_imag_y_den_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_imag_beta_den_Z
       (rfv_den two) (rfv_den t) (rfv_num one) (rfv_den one)
       (rfv_num t) (rfv_den (rev_imag_scale e)) n m)
    (rfv_den (rev_dir_x e))
    (ellipse_imag_beta_den_deg_Z n m) m.

Definition ellipse_param_imag_y_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_imag_beta_num_deg_Z n m)
    (ellipse_imag_beta_den_deg_Z n m) n m.

Definition ellipse_param_imag_y_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_imag_beta_num_deg_Z n m)
    (ellipse_imag_beta_den_deg_Z n m) n m.

Definition ellipse_param_y_shift_num_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    (ellipse_param_real_y_num_val_Z e one t n m)
    (ellipse_param_real_y_den_val_Z e one t n m)
    (ellipse_param_imag_y_num_val_Z e one two t n m)
    (ellipse_param_imag_y_den_val_Z e one two t n m)
    (ellipse_param_real_y_num_deg_val_Z n m)
    (ellipse_param_real_y_den_deg_val_Z n m)
    (ellipse_param_imag_y_num_deg_val_Z n m)
    (ellipse_param_imag_y_den_deg_val_Z n m).

Definition ellipse_param_y_shift_den_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    (ellipse_param_real_y_den_val_Z e one t n m)
    (ellipse_param_imag_y_den_val_Z e one two t n m)
    (ellipse_param_real_y_den_deg_val_Z n m)
    (ellipse_param_imag_y_den_deg_val_Z n m).

Definition ellipse_param_y_shift_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (ellipse_param_real_y_num_deg_val_Z n m)
    (ellipse_param_real_y_den_deg_val_Z n m)
    (ellipse_param_imag_y_num_deg_val_Z n m)
    (ellipse_param_imag_y_den_deg_val_Z n m).

Definition ellipse_param_y_shift_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (ellipse_param_real_y_num_deg_val_Z n m)
    (ellipse_param_real_y_den_deg_val_Z n m)
    (ellipse_param_imag_y_num_deg_val_Z n m)
    (ellipse_param_imag_y_den_deg_val_Z n m).

Definition rat_ellipse_param_after_ymul_ready_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Prop :=
  rat_poly_add_general_call_ready_Z
    (ellipse_param_real_y_num_val_Z e one t n m)
    (ellipse_param_real_y_den_val_Z e one t n m)
    (ellipse_param_imag_y_num_val_Z e one two t n m)
    (ellipse_param_imag_y_den_val_Z e one two t n m)
    (ellipse_param_real_y_num_deg_val_Z n m)
    (ellipse_param_real_y_den_deg_val_Z n m)
    (ellipse_param_imag_y_num_deg_val_Z n m)
    (ellipse_param_imag_y_den_deg_val_Z n m).

Definition rat_ellipse_param_after_yshift_ready_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Prop :=
  rat_poly_add_general_call_ready_Z
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (ellipse_param_y_shift_num_val_Z e one two t n m)
    (ellipse_param_y_shift_den_val_Z e one two t n m)
    n m
    (ellipse_param_y_shift_num_deg_val_Z n m)
    (ellipse_param_y_shift_den_deg_val_Z n m).

Definition ellipse_param_out_y_num_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (ellipse_param_y_shift_num_val_Z e one two t n m)
    (ellipse_param_y_shift_den_val_Z e one two t n m)
    n m
    (ellipse_param_y_shift_num_deg_val_Z n m)
    (ellipse_param_y_shift_den_deg_val_Z n m).

Definition ellipse_param_out_y_den_val_Z
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    (rfv_den (rev_center_y e))
    (ellipse_param_y_shift_den_val_Z e one two t n m)
    m
    (ellipse_param_y_shift_den_deg_val_Z n m).

Definition ellipse_param_out_y_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    n m
    (ellipse_param_y_shift_num_deg_val_Z n m)
    (ellipse_param_y_shift_den_deg_val_Z n m).

Definition ellipse_param_out_y_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    n m
    (ellipse_param_y_shift_num_deg_val_Z n m)
    (ellipse_param_y_shift_den_deg_val_Z n m).

Definition rat_ellipse_param_after_ymul_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "x"))
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m)
    (ellipse_out_x_num_Z
       (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
       (rfv_num one) (rfv_den one) (rfv_num two) (rfv_den two)
       (rfv_num t) (rfv_den t) (rfv_num (rev_real_scale e))
       (rfv_den (rev_real_scale e)) (rfv_num (rev_imag_scale e))
       (rfv_den (rev_imag_scale e)) (rfv_num (rev_dir_x e))
       (rfv_den (rev_dir_x e)) (rfv_num (rev_dir_y e))
       (rfv_den (rev_dir_y e)) n m)
    (ellipse_out_x_den_Z
       (rfv_den (rev_center_x e)) (rfv_den one) (rfv_den two)
       (rfv_den t) (rfv_num one) (rfv_num t)
       (rfv_den (rev_real_scale e)) (rfv_den (rev_imag_scale e))
       (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_y e)) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "y"))
    (ellipse_param_out_y_num_deg_val_Z n m)
    (ellipse_param_out_y_den_deg_val_Z n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_y"))
    (ellipse_param_real_y_num_deg_val_Z n m)
    (ellipse_param_real_y_den_deg_val_Z n m)
    (ellipse_param_real_y_num_val_Z e one t n m)
    (ellipse_param_real_y_den_val_Z e one t n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_y"))
    (ellipse_param_imag_y_num_deg_val_Z n m)
    (ellipse_param_imag_y_den_deg_val_Z n m)
    (ellipse_param_imag_y_num_val_Z e one two t n m)
    (ellipse_param_imag_y_den_val_Z e one two t n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "y_shift"))
    (ellipse_param_y_shift_num_deg_val_Z n m)
    (ellipse_param_y_shift_den_deg_val_Z n m) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_real_y")) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_imag_y")) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_y_shift"))
    (rat_poly_general_num_deg_Z
       (ellipse_param_real_y_num_deg_val_Z n m)
       (ellipse_param_imag_y_num_deg_val_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_param_real_y_den_deg_val_Z n m)
       (ellipse_param_imag_y_den_deg_val_Z n m))
    (ellipse_param_y_shift_num_deg_val_Z n m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (ellipse_param_y_shift_num_deg_val_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_param_y_shift_den_deg_val_Z n m))
    (ellipse_param_out_y_num_deg_val_Z n m) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z t_ptr n m (rfv_num t) (rfv_den t) **
  rat_poly_store_value_exists_Z one_ptr n m (rfv_num one) (rfv_den one) **
  rat_poly_store_value_exists_Z two_ptr n m (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_after_yshift_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "x"))
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m)
    (ellipse_out_x_num_Z
       (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
       (rfv_num one) (rfv_den one) (rfv_num two) (rfv_den two)
       (rfv_num t) (rfv_den t) (rfv_num (rev_real_scale e))
       (rfv_den (rev_real_scale e)) (rfv_num (rev_imag_scale e))
       (rfv_den (rev_imag_scale e)) (rfv_num (rev_dir_x e))
       (rfv_den (rev_dir_x e)) (rfv_num (rev_dir_y e))
       (rfv_den (rev_dir_y e)) n m)
    (ellipse_out_x_den_Z
       (rfv_den (rev_center_x e)) (rfv_den one) (rfv_den two)
       (rfv_den t) (rfv_num one) (rfv_num t)
       (rfv_den (rev_real_scale e)) (rfv_den (rev_imag_scale e))
       (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_y e)) n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "y"))
    (ellipse_param_out_y_num_deg_val_Z n m)
    (ellipse_param_out_y_den_deg_val_Z n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "y_shift"))
    (ellipse_param_y_shift_num_deg_val_Z n m)
    (ellipse_param_y_shift_den_deg_val_Z n m)
    (ellipse_param_y_shift_num_val_Z e one two t n m)
    (ellipse_param_y_shift_den_val_Z e one two t n m) **
  rat_poly_binary_workspace_tmp_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_y_shift")) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (ellipse_param_y_shift_num_deg_val_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_param_y_shift_den_deg_val_Z n m))
    (ellipse_param_out_y_num_deg_val_Z n m) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z t_ptr n m (rfv_num t) (rfv_den t) **
  rat_poly_store_value_exists_Z one_ptr n m (rfv_num one) (rfv_den one) **
  rat_poly_store_value_exists_Z two_ptr n m (rfv_num two) (rfv_den two).

Definition rat_ellipse_param_result_frame_val_Z
  (ws e_ptr t_ptr one_ptr two_ptr : addr)
  (e : rat_ellipse_val) (one two t : rat_frac_val) (n m : Z) : Assertion :=
  rat_ellipse_param_result_frame_Z
    ws e_ptr t_ptr one_ptr two_ptr
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (rfv_num one) (rfv_den one)
    (rfv_num two) (rfv_den two)
    (rfv_num t) (rfv_den t)
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
    (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e))
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    n m.

Definition record_ellipse_missed_out_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    n m (ellipse_missed_real_num_deg_Z n m) (ellipse_missed_real_den_deg_Z n m).

Definition record_ellipse_missed_out_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    n m (ellipse_missed_real_num_deg_Z n m) (ellipse_missed_real_den_deg_Z n m).

Definition rat_ellipse_missed_point_val
  (e : rat_ellipse_val) (n m : Z) : rat_point_val :=
  mk_rat_point_val
    (mk_rat_frac_val
       (ellipse_missed_out_x_num_Z
          (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
          (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
          (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
          n m)
       (ellipse_missed_out_x_den_Z
          (rfv_den (rev_center_x e))
          (rfv_den (rev_real_scale e))
          (rfv_den (rev_dir_x e))
          n m)
       (record_ellipse_missed_out_num_deg_Z n m)
       (record_ellipse_missed_out_den_deg_Z n m))
    (mk_rat_frac_val
       (ellipse_missed_out_y_num_Z
          (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
          (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
          (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
          n m)
       (ellipse_missed_out_y_den_Z
          (rfv_den (rev_center_y e))
          (rfv_den (rev_real_scale e))
          (rfv_den (rev_dir_y e))
          n m)
       (record_ellipse_missed_out_num_deg_Z n m)
       (record_ellipse_missed_out_den_deg_Z n m)).

Definition rat_ellipse_missed_point_spec_val_R
  (out : rat_point_val) (e : rat_ellipse_val) : Prop :=
  rat_ellipse_missed_point_spec_R
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    (rfv_num (rpv_x out)) (rfv_den (rpv_x out))
    (rfv_num (rpv_y out)) (rfv_den (rpv_y out)).

Definition rat_ellipse_missed_point_call_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_ellipse_missed_point_call_ready_Z
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    n m.

Definition rat_ellipse_missed_point_call_frame_val_Z
  (ws e_ptr zero_ptr : addr) (e : rat_ellipse_val) (zero : rat_frac_val)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x"))
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y"))
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "real_scale"))
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "imag_scale"))
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_x"))
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    (&(e_ptr # "rat_ellipse" ->ₛ "dir_y"))
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z zero_ptr n m (rfv_num zero) (rfv_den zero) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "real_x"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "real_y"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "out" .ₛ "x"))
    (record_ellipse_missed_out_num_deg_Z n m)
    (record_ellipse_missed_out_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "out" .ₛ "y"))
    (record_ellipse_missed_out_num_deg_Z n m)
    (record_ellipse_missed_out_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "op_real_x"))
    (rat_poly_general_num_deg_Z n n) (rat_poly_general_den_deg_Z m m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "op_real_y"))
    (rat_poly_general_num_deg_Z n n) (rat_poly_general_den_deg_Z m m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "op_out_x"))
    (rat_poly_general_num_deg_Z n (rat_poly_mul_general_num_deg_Z n m n m))
    (rat_poly_general_den_deg_Z m (rat_poly_mul_general_den_deg_Z n m n m))
    (record_ellipse_missed_out_num_deg_Z n m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (rat_poly_mul_general_num_deg_Z n m n m))
    (rat_poly_general_den_deg_Z m (rat_poly_mul_general_den_deg_Z n m n m))
    (record_ellipse_missed_out_num_deg_Z n m).

Definition rat_ellipse_missed_point_result_frame_val_Z
  (ws e_ptr zero_ptr : addr) (e : rat_ellipse_val) (zero : rat_frac_val)
  (n m : Z) : Assertion :=
  rat_ellipse_missed_point_result_frame_Z
    ws e_ptr zero_ptr
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
    (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e))
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    (rfv_num zero) (rfv_den zero)
    n m.

Definition rat_ellipse_conic_raw_spec_val_R
  (e : rat_ellipse_val) (c : rat_conic_val) : Prop :=
  rat_ellipse_conic_raw_spec_R
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e))
    (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e))
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    (rfv_num (rcv_A c)) (rfv_den (rcv_A c))
    (rfv_num (rcv_B c)) (rfv_den (rcv_B c))
    (rfv_num (rcv_C c)) (rfv_den (rcv_C c))
    (rfv_num (rcv_D c)) (rfv_den (rcv_D c))
    (rfv_num (rcv_E c)) (rfv_den (rcv_E c))
    (rfv_num (rcv_F c)) (rfv_den (rcv_F c)).

Definition rat_ellipse_conic_raw_core_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_poly_two_spec_val_R two /\
  rat_poly_square_general_call_ready_Z
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) n m /\
  rat_poly_square_general_call_ready_Z
    (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) n m /\
  rat_poly_square_general_call_ready_Z
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) n m /\
  rat_poly_square_general_call_ready_Z
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) n m /\
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    n m n m.

Definition rat_ellipse_conic_raw_input_store_val_Z
  (e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    &( e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "x" )
    n m (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e)) **
  rat_poly_store_value_exists_Z
    &( e_ptr # "rat_ellipse" ->ₛ "center" .ₛ "y" )
    n m (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e)) **
  rat_poly_store_value_exists_Z
    &( e_ptr # "rat_ellipse" ->ₛ "real_scale" )
    n m (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) **
  rat_poly_store_value_exists_Z
    &( e_ptr # "rat_ellipse" ->ₛ "imag_scale" )
    n m (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) **
  rat_poly_store_value_exists_Z
    &( e_ptr # "rat_ellipse" ->ₛ "dir_x" )
    n m (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) **
  rat_poly_store_value_exists_Z
    &( e_ptr # "rat_ellipse" ->ₛ "dir_y" )
    n m (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) **
  rat_poly_store_value_exists_Z
    two_ptr n m (rfv_num two) (rfv_den two).

Definition rat_ellipse_conic_raw_square_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_poly_square_general_call_ready_Z
    (rfv_num (rev_real_scale e)) (rfv_den (rev_real_scale e)) n m /\
  rat_poly_square_general_call_ready_Z
    (rfv_num (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) n m /\
  rat_poly_square_general_call_ready_Z
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e)) n m /\
  rat_poly_square_general_call_ready_Z
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) n m.

Definition rat_ellipse_conic_raw_square_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_dirxy_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    n m n m.

Definition rat_ellipse_conic_raw_dirxy_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_dir_norm_add_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_poly_add_general_call_ready_Z
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_dir_x e)) (rfv_num (rev_dir_x e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_x e)) m m)
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_dir_y e)) (rfv_num (rev_dir_y e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_dir_y e)) (rfv_den (rev_dir_y e)) m m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition rat_ellipse_conic_raw_dir_norm_add_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_dir_norm_square_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_poly_square_general_call_ready_Z
    (rat_poly_add_general_num_Z
       (rat_poly_mul_general_num_Z
          (rfv_num (rev_dir_x e)) (rfv_num (rev_dir_x e)) n n)
       (rat_poly_mul_general_den_Z
          (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_x e)) m m)
       (rat_poly_mul_general_num_Z
          (rfv_num (rev_dir_y e)) (rfv_num (rev_dir_y e)) n n)
       (rat_poly_mul_general_den_Z
          (rfv_den (rev_dir_y e)) (rfv_den (rev_dir_y e)) m m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_Z
       (rat_poly_mul_general_den_Z
          (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_x e)) m m)
       (rat_poly_mul_general_den_Z
          (rfv_den (rev_dir_y e)) (rfv_den (rev_dir_y e)) m m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)).

Definition rat_ellipse_conic_raw_dir_norm_square_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_center_dot_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  let dx_cx_num :=
      rat_poly_mul_general_num_Z
        (rfv_num (rev_dir_x e)) (rfv_num (rev_center_x e)) n n in
  let dx_cx_den :=
      rat_poly_mul_general_den_Z
        (rfv_den (rev_dir_x e)) (rfv_den (rev_center_x e)) m m in
  let dy_cy_num :=
      rat_poly_mul_general_num_Z
        (rfv_num (rev_dir_y e)) (rfv_num (rev_center_y e)) n n in
  let dy_cy_den :=
      rat_poly_mul_general_den_Z
        (rfv_den (rev_dir_y e)) (rfv_den (rev_center_y e)) m m in
  let mul_n := rat_poly_mul_general_num_deg_Z n m n m in
  let mul_m := rat_poly_mul_general_den_deg_Z n m n m in
  let dot_n := rat_poly_add_general_num_deg_Z mul_n mul_m mul_n mul_m in
  let dot_m := rat_poly_add_general_den_deg_Z mul_n mul_m mul_n mul_m in
  let dot_num :=
      rat_poly_add_general_num_Z
        dx_cx_num dx_cx_den dy_cy_num dy_cy_den
        mul_n mul_m mul_n mul_m in
  let dot_den :=
      rat_poly_add_general_den_Z dx_cx_den dy_cy_den mul_m mul_m in
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    n m n m /\
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    n m n m /\
  rat_poly_add_general_call_ready_Z
    dx_cx_num dx_cx_den dy_cy_num dy_cy_den
    mul_n mul_m mul_n mul_m /\
  rat_poly_neg_call_ready_Z dot_num dot_den dot_n dot_m.

Definition rat_ellipse_conic_raw_center_dot_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_center_cross_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  let dy_cx_num :=
      rat_poly_mul_general_num_Z
        (rfv_num (rev_dir_y e)) (rfv_num (rev_center_x e)) n n in
  let dy_cx_den :=
      rat_poly_mul_general_den_Z
        (rfv_den (rev_dir_y e)) (rfv_den (rev_center_x e)) m m in
  let dx_cy_num :=
      rat_poly_mul_general_num_Z
        (rfv_num (rev_dir_x e)) (rfv_num (rev_center_y e)) n n in
  let dx_cy_den :=
      rat_poly_mul_general_den_Z
        (rfv_den (rev_dir_x e)) (rfv_den (rev_center_y e)) m m in
  let mul_n := rat_poly_mul_general_num_deg_Z n m n m in
  let mul_m := rat_poly_mul_general_den_deg_Z n m n m in
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    n m n m /\
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    n m n m /\
  rat_poly_sub_general_call_ready_Z
    dy_cx_num dy_cx_den dx_cy_num dx_cy_den
    mul_n mul_m mul_n mul_m.

Definition rat_ellipse_conic_raw_center_cross_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_after_center_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_after_a_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_after_b_sub_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_after_b_mul_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_b_done_val_Z
  (ws : addr) (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z)
  : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_after_b_two_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_center_dot_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  mk_rat_frac_val
    (ellipse_center_dot_num_Z
       (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
       (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
       (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
       (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) n m)
    (ellipse_center_dot_den_Z
       (rfv_den (rev_center_x e)) (rfv_den (rev_center_y e))
       (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_y e)) n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition rat_ellipse_neg_center_dot_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  mk_rat_frac_val
    (poly_neg_Z (rfv_num (rat_ellipse_center_dot_val_Z e n m)))
    (rfv_den (rat_ellipse_center_dot_val_Z e n m))
    (rfv_num_deg (rat_ellipse_center_dot_val_Z e n m))
    (rfv_den_deg (rat_ellipse_center_dot_val_Z e n m)).

Definition rat_ellipse_center_cross_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  mk_rat_frac_val
    (ellipse_center_cross_num_Z
       (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
       (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
       (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
       (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) n m)
    (ellipse_center_cross_den_Z
       (rfv_den (rev_center_x e)) (rfv_den (rev_center_y e))
       (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_y e)) n m)
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition rat_ellipse_conic_raw_center_square_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_frac_square_call_ready_Z (rat_ellipse_neg_center_dot_val_Z e n m) /\
  rat_frac_square_call_ready_Z (rat_ellipse_center_cross_val_Z e n m).

Definition rat_ellipse_conic_raw_center_square_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_neg_center_square_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_after_neg_center_square_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_center_cross_square_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_initial_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_ellipse_conic_raw_core_ready_val_Z e two n m /\
  rat_poly_add_general_call_ready_Z
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_dir_x e)) (rfv_num (rev_dir_x e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_x e)) m m)
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_dir_y e)) (rfv_num (rev_dir_y e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_dir_y e)) (rfv_den (rev_dir_y e)) m m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_square_general_call_ready_Z
    (rat_poly_add_general_num_Z
       (rat_poly_mul_general_num_Z
          (rfv_num (rev_dir_x e)) (rfv_num (rev_dir_x e)) n n)
       (rat_poly_mul_general_den_Z
          (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_x e)) m m)
       (rat_poly_mul_general_num_Z
          (rfv_num (rev_dir_y e)) (rfv_num (rev_dir_y e)) n n)
       (rat_poly_mul_general_den_Z
          (rfv_den (rev_dir_y e)) (rfv_den (rev_dir_y e)) m m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_Z
       (rat_poly_mul_general_den_Z
          (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_x e)) m m)
       (rat_poly_mul_general_den_Z
          (rfv_den (rev_dir_y e)) (rfv_den (rev_dir_y e)) m m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) /\
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    n m n m /\
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    n m n m /\
  rat_poly_add_general_call_ready_Z
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_dir_x e)) (rfv_num (rev_center_x e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_dir_x e)) (rfv_den (rev_center_x e)) m m)
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_dir_y e)) (rfv_num (rev_center_y e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_dir_y e)) (rfv_den (rev_center_y e)) m m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) /\
  rat_poly_neg_call_ready_Z
    (ellipse_center_dot_num_Z
       (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
       (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
       (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
       (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e)) n m)
    (ellipse_center_dot_den_Z
       (rfv_den (rev_center_x e)) (rfv_den (rev_center_y e))
       (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_y e)) n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_y e)) (rfv_den (rev_dir_y e))
    (rfv_num (rev_center_x e)) (rfv_den (rev_center_x e))
    n m n m /\
  rat_poly_mul_general_call_ready_Z
    (rfv_num (rev_dir_x e)) (rfv_den (rev_dir_x e))
    (rfv_num (rev_center_y e)) (rfv_den (rev_center_y e))
    n m n m /\
  rat_poly_sub_general_call_ready_Z
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_dir_y e)) (rfv_num (rev_center_x e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_dir_y e)) (rfv_den (rev_center_x e)) m m)
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_dir_x e)) (rfv_num (rev_center_y e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_dir_x e)) (rfv_den (rev_center_y e)) m m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m).

Definition rat_ellipse_conic_raw_a1_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_imag_scale e)) (rfv_num (rev_imag_scale e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_imag_scale e)) (rfv_den (rev_imag_scale e)) m m)
    (rat_poly_mul_general_num_Z
       (rfv_num (rev_dir_x e)) (rfv_num (rev_dir_x e)) n n)
    (rat_poly_mul_general_den_Z
       (rfv_den (rev_dir_x e)) (rfv_den (rev_dir_x e)) m m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition rat_ellipse_conic_raw_a1_tmp_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_a_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  let imag2 := rat_frac_square_val (rev_imag_scale e) in
  let dir_x2 := rat_frac_square_val (rev_dir_x e) in
  let real2 := rat_frac_square_val (rev_real_scale e) in
  let dir_y2 := rat_frac_square_val (rev_dir_y e) in
  let a1 := rat_frac_mul_val imag2 dir_x2 in
  let a2 := rat_frac_mul_val real2 dir_y2 in
  rat_frac_mul_call_ready_Z imag2 dir_x2 /\
  rat_frac_mul_call_ready_Z real2 dir_y2 /\
  rat_frac_add_call_ready_Z a1 a2.

Definition rat_ellipse_conic_raw_a_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition ellipse_raw_a1_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_raw_a1_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_raw_a2_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_raw_a2_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_raw_a_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (ellipse_raw_a1_num_deg_Z n m)
    (ellipse_raw_a1_den_deg_Z n m)
    (ellipse_raw_a2_num_deg_Z n m)
    (ellipse_raw_a2_den_deg_Z n m).

Definition ellipse_raw_a_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (ellipse_raw_a1_num_deg_Z n m)
    (ellipse_raw_a1_den_deg_Z n m)
    (ellipse_raw_a2_num_deg_Z n m)
    (ellipse_raw_a2_den_deg_Z n m).

Definition rat_ellipse_conic_raw_b_sub_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  let imag2 := rat_frac_square_val (rev_imag_scale e) in
  let real2 := rat_frac_square_val (rev_real_scale e) in
  rat_frac_sub_call_ready_Z imag2 real2.

Definition rat_ellipse_conic_raw_b_sub_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_b_mul_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  let imag2 := rat_frac_square_val (rev_imag_scale e) in
  let real2 := rat_frac_square_val (rev_real_scale e) in
  let dir_xy := rat_frac_mul_val (rev_dir_x e) (rev_dir_y e) in
  let b_base := rat_frac_sub_val imag2 real2 in
  rat_frac_mul_call_ready_Z b_base dir_xy.

Definition rat_ellipse_conic_raw_b_mul_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_b_two_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  let imag2 := rat_frac_square_val (rev_imag_scale e) in
  let real2 := rat_frac_square_val (rev_real_scale e) in
  let dir_xy := rat_frac_mul_val (rev_dir_x e) (rev_dir_y e) in
  let b_base := rat_frac_sub_val imag2 real2 in
  let b_core := rat_frac_mul_val b_base dir_xy in
  rat_frac_mul_call_ready_Z b_core two.

Definition rat_ellipse_conic_raw_b_two_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_left_seed_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  let imag2 := rat_frac_square_val (rev_imag_scale e) in
  rat_frac_mul_call_ready_Z imag2 (rev_dir_x e).

Definition rat_ellipse_conic_raw_d_left_seed_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition ellipse_d_left_seed_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (rat_frac_square_val (rev_imag_scale e))
    (rev_dir_x e).

Definition rat_ellipse_conic_raw_d_left_core_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z
    (ellipse_d_left_seed_val_Z e n m)
    (rat_ellipse_neg_center_dot_val_Z e n m).

Definition ellipse_d_left_core_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (ellipse_d_left_seed_val_Z e n m)
    (rat_ellipse_neg_center_dot_val_Z e n m).

Definition ellipse_raw_d_seed_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    n m.

Definition ellipse_raw_d_seed_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    n m.

Definition ellipse_raw_d_core_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_d_seed_num_deg_Z n m)
    (ellipse_raw_d_seed_den_deg_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_raw_d_core_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_d_seed_num_deg_Z n m)
    (ellipse_raw_d_seed_den_deg_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition rat_ellipse_conic_raw_after_d_left_seed_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_right_seed_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  let real2 := rat_frac_square_val (rev_real_scale e) in
  rat_frac_mul_call_ready_Z real2 (rev_dir_y e).

Definition rat_ellipse_conic_raw_d_right_seed_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_left_core_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_left_two_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z (ellipse_d_left_core_val_Z e n m) two.

Definition rat_ellipse_conic_raw_after_d_left_core_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_left_two_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_left_two_workspace_record_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition ellipse_d_left_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val (ellipse_d_left_core_val_Z e n m) two.

Definition rat_ellipse_conic_raw_after_d_left_two_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition ellipse_d_right_seed_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (rat_frac_square_val (rev_real_scale e))
    (rev_dir_y e).

Definition rat_ellipse_conic_raw_d_right_core_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z
    (ellipse_d_right_seed_val_Z e n m)
    (rat_ellipse_center_cross_val_Z e n m).

Definition rat_ellipse_conic_raw_after_d_right_seed_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_right_core_workspace_record_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition ellipse_d_right_core_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (ellipse_d_right_seed_val_Z e n m)
    (rat_ellipse_center_cross_val_Z e n m).

Definition ellipse_d_core_sub_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_sub_val (ellipse_d_left_core_val_Z e n m)
                   (ellipse_d_right_core_val_Z e n m).

Definition rat_ellipse_conic_raw_d_right_two_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z (ellipse_d_right_core_val_Z e n m) two.

Definition rat_ellipse_conic_raw_after_d_right_core_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_right_two_workspace_record_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition ellipse_d_right_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val (ellipse_d_right_core_val_Z e n m) two.

Definition ellipse_raw_d_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val (ellipse_d_core_sub_val_Z e n m) two.

Definition rat_ellipse_conic_raw_after_d_left_core_for_right_seed_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_after_d_right_core_for_core_sub_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_after_d_right_seed_for_core_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_core_sub_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_frac_sub_call_ready_Z (ellipse_d_left_core_val_Z e n m)
                            (ellipse_d_right_core_val_Z e n m).

Definition rat_ellipse_conic_raw_after_d_core_sub_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_two_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z (ellipse_d_core_sub_val_Z e n m) two.

Definition rat_ellipse_conic_raw_d_core_sub_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_two_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_after_d_done_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_sub_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_frac_sub_call_ready_Z (ellipse_d_left_val_Z e two n m)
                            (ellipse_d_right_val_Z e two n m).

Definition rat_ellipse_conic_raw_after_d_right_two_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_sub_terms_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z)
  : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_sub_workspace_exact_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_sub_workspace_record_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition ellipse_d_left_term_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m) n m.

Definition ellipse_d_left_term_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m) n m.

Definition ellipse_d_right_core_record_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_mul_general_num_deg_Z
      (rat_poly_square_general_num_deg_Z n m)
      (rat_poly_square_general_den_deg_Z n m) n m)
    (rat_poly_mul_general_den_deg_Z
      (rat_poly_square_general_num_deg_Z n m)
      (rat_poly_square_general_den_deg_Z n m) n m)
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition ellipse_d_right_core_record_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_mul_general_num_deg_Z
      (rat_poly_square_general_num_deg_Z n m)
      (rat_poly_square_general_den_deg_Z n m) n m)
    (rat_poly_mul_general_den_deg_Z
      (rat_poly_square_general_num_deg_Z n m)
      (rat_poly_square_general_den_deg_Z n m) n m)
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition ellipse_d_right_term_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_d_right_core_record_num_deg_Z n m)
    (ellipse_d_right_core_record_den_deg_Z n m) n m.

Definition ellipse_d_right_term_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_d_right_core_record_num_deg_Z n m)
    (ellipse_d_right_core_record_den_deg_Z n m) n m.

Definition ellipse_d_core_sub_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m)
    (ellipse_d_right_core_record_num_deg_Z n m)
    (ellipse_d_right_core_record_den_deg_Z n m).

Definition ellipse_d_core_sub_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m)
    (ellipse_d_right_core_record_num_deg_Z n m)
    (ellipse_d_right_core_record_den_deg_Z n m).

Definition ellipse_raw_d_record_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_d_core_sub_num_deg_Z n m)
    (ellipse_d_core_sub_den_deg_Z n m) n m.

Definition ellipse_raw_d_record_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_d_core_sub_num_deg_Z n m)
    (ellipse_d_core_sub_den_deg_Z n m) n m.

Definition rat_ellipse_conic_raw_d_right_core_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_d_right_two_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_c_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion :=
  emp.

Definition ellipse_c_left_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (rat_frac_square_val (rev_imag_scale e))
    (rat_frac_square_val (rev_dir_y e)).

Definition ellipse_c_right_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (rat_frac_square_val (rev_real_scale e))
    (rat_frac_square_val (rev_dir_x e)).

Definition ellipse_raw_c_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_add_val (ellipse_c_left_val_Z e n m)
                   (ellipse_c_right_val_Z e n m).

Definition rat_ellipse_conic_raw_after_c_done_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion :=
  emp.

Definition ellipse_center_dot_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m).

Definition ellipse_center_dot_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m).

Definition ellipse_center_cross_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m).

Definition ellipse_center_cross_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m).

Definition ellipse_raw_e_seed_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition ellipse_raw_e_seed_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition ellipse_raw_e_core_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_e_seed_num_deg_val_Z n m)
    (ellipse_raw_e_seed_den_deg_val_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_raw_e_core_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_e_seed_num_deg_val_Z n m)
    (ellipse_raw_e_seed_den_deg_val_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_raw_e_term_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_e_core_num_deg_val_Z n m)
    (ellipse_raw_e_core_den_deg_val_Z n m) n m.

Definition ellipse_raw_e_term_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_e_core_num_deg_val_Z n m)
    (ellipse_raw_e_core_den_deg_val_Z n m) n m.

Definition ellipse_raw_e_right_core_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_e_seed_num_deg_val_Z n m)
    (ellipse_raw_e_seed_den_deg_val_Z n m)
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition ellipse_raw_e_right_core_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_e_seed_num_deg_val_Z n m)
    (ellipse_raw_e_seed_den_deg_val_Z n m)
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition ellipse_raw_e_core_sum_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (ellipse_raw_e_core_num_deg_val_Z n m)
    (ellipse_raw_e_core_den_deg_val_Z n m)
    (ellipse_raw_e_right_core_num_deg_val_Z n m)
    (ellipse_raw_e_right_core_den_deg_val_Z n m).

Definition ellipse_raw_e_core_sum_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (ellipse_raw_e_core_num_deg_val_Z n m)
    (ellipse_raw_e_core_den_deg_val_Z n m)
    (ellipse_raw_e_right_core_num_deg_val_Z n m)
    (ellipse_raw_e_right_core_den_deg_val_Z n m).

Definition ellipse_raw_e_left_num_deg_val_Z (n m : Z) : Z :=
  ellipse_raw_e_core_sum_num_deg_val_Z n m.

Definition ellipse_raw_e_left_den_deg_val_Z (n m : Z) : Z :=
  ellipse_raw_e_core_sum_den_deg_val_Z n m.

Definition rat_ellipse_conic_raw_e_left_seed_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z
    (rat_frac_square_val (rev_imag_scale e)) (rev_dir_y e).

Definition ellipse_e_left_seed_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val (rat_frac_square_val (rev_imag_scale e)) (rev_dir_y e).

Definition rat_ellipse_conic_raw_e_left_seed_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_left_seed_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_left_core_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z
    (ellipse_e_left_seed_val_Z e n m) (rat_ellipse_neg_center_dot_val_Z e n m).

Definition ellipse_e_left_core_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (ellipse_e_left_seed_val_Z e n m)
    (rat_ellipse_neg_center_dot_val_Z e n m).

Definition rat_ellipse_conic_raw_e_left_core_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_left_core_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_left_two_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z (ellipse_e_left_core_val_Z e n m) two.

Definition ellipse_e_left_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val (ellipse_e_left_core_val_Z e n m) two.

Definition rat_ellipse_conic_raw_e_left_two_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_left_two_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_right_seed_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z
    (rat_frac_square_val (rev_real_scale e)) (rev_dir_x e).

Definition ellipse_e_right_seed_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val (rat_frac_square_val (rev_real_scale e)) (rev_dir_x e).

Definition rat_ellipse_conic_raw_e_right_seed_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_right_seed_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_right_core_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z
    (ellipse_e_right_seed_val_Z e n m) (rat_ellipse_center_cross_val_Z e n m).

Definition ellipse_e_right_core_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (ellipse_e_right_seed_val_Z e n m)
    (rat_ellipse_center_cross_val_Z e n m).

Definition rat_ellipse_conic_raw_e_right_core_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_right_core_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_right_two_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z (ellipse_e_right_core_val_Z e n m) two.

Definition ellipse_e_right_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val (ellipse_e_right_core_val_Z e n m) two.

Definition ellipse_e_core_sum_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_add_val (ellipse_e_left_core_val_Z e n m)
                   (ellipse_e_right_core_val_Z e n m).

Definition ellipse_raw_e_left_num_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : list Z :=
  rfv_num (ellipse_e_core_sum_val_Z e n m).

Definition ellipse_raw_e_left_den_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : list Z :=
  rfv_den (ellipse_e_core_sum_val_Z e n m).

Definition ellipse_raw_e_right_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_e_core_num_deg_val_Z n m)
    (ellipse_raw_e_core_den_deg_val_Z n m) n m.

Definition ellipse_raw_e_right_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_e_core_num_deg_val_Z n m)
    (ellipse_raw_e_core_den_deg_val_Z n m) n m.

Definition ellipse_raw_e_right_num_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : list Z :=
  rfv_num (ellipse_e_right_val_Z e two n m).

Definition ellipse_raw_e_right_den_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : list Z :=
  rfv_den (ellipse_e_right_val_Z e two n m).

Definition ellipse_raw_e_num_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_e_core_sum_num_deg_val_Z n m)
    (ellipse_raw_e_core_sum_den_deg_val_Z n m) n m.

Definition ellipse_raw_e_den_deg_val_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_e_core_sum_num_deg_val_Z n m)
    (ellipse_raw_e_core_sum_den_deg_val_Z n m) n m.

Definition ellipse_raw_e_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val (ellipse_e_core_sum_val_Z e n m) two.

Definition ellipse_raw_e_num_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : list Z :=
  rfv_num (ellipse_raw_e_val_Z e two n m).

Definition ellipse_raw_e_den_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : list Z :=
  rfv_den (ellipse_raw_e_val_Z e two n m).

Definition ellipse_imag2_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (rat_frac_square_val (rev_imag_scale e)).

Definition ellipse_imag2_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (rat_frac_square_val (rev_imag_scale e)).

Definition ellipse_dir_x_num_val_Z (e : rat_ellipse_val) : list Z :=
  rfv_num (rev_dir_x e).

Definition ellipse_dir_x_den_val_Z (e : rat_ellipse_val) : list Z :=
  rfv_den (rev_dir_x e).

Definition ellipse_dir_y_num_val_Z (e : rat_ellipse_val) : list Z :=
  rfv_num (rev_dir_y e).

Definition ellipse_dir_y_den_val_Z (e : rat_ellipse_val) : list Z :=
  rfv_den (rev_dir_y e).

Definition ellipse_neg_center_dot2_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (rat_frac_square_val (rat_ellipse_neg_center_dot_val_Z e n m)).

Definition ellipse_neg_center_dot2_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (rat_frac_square_val (rat_ellipse_neg_center_dot_val_Z e n m)).

Definition rat_ellipse_conic_raw_e_right_two_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_right_two_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_add_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_frac_add_call_ready_Z
    (ellipse_e_left_val_Z e two n m) (ellipse_e_right_val_Z e two n m).

Definition rat_ellipse_conic_raw_e_core_add_ready_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_frac_add_call_ready_Z
    (ellipse_e_left_core_val_Z e n m) (ellipse_e_right_core_val_Z e n m).

Definition rat_ellipse_conic_raw_e_two_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z (ellipse_e_core_sum_val_Z e n m) two.

Definition rat_ellipse_conic_raw_e_add_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_two_workspace_val_Z
  (ws : addr) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_left_core_for_right_seed_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_right_seed_for_core_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_right_core_for_core_add_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_core_add_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_done_frame_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_left_seed_ready_record_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_ellipse_conic_raw_e_left_seed_ready_val_Z e n m.

Definition rat_ellipse_conic_raw_e_left_seed_workspace_record_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_left_seed_frame_record_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_left_core_ready_record_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_ellipse_conic_raw_e_left_core_ready_val_Z e n m.

Definition rat_ellipse_conic_raw_e_left_core_workspace_record_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_right_seed_ready_record_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_ellipse_conic_raw_e_right_seed_ready_val_Z e n m.

Definition rat_ellipse_conic_raw_e_right_seed_workspace_record_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_left_core_for_right_seed_frame_record_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_right_core_ready_record_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_ellipse_conic_raw_e_right_core_ready_val_Z e n m.

Definition rat_ellipse_conic_raw_e_right_core_workspace_record_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_right_seed_for_core_frame_record_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_core_add_ready_record_val_Z
  (e : rat_ellipse_val) (n m : Z) : Prop :=
  rat_ellipse_conic_raw_e_core_add_ready_val_Z e n m.

Definition rat_ellipse_conic_raw_e_core_add_workspace_record_val_Z
  (ws : addr) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_right_core_for_core_add_frame_record_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_e_two_ready_record_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_ellipse_conic_raw_e_two_ready_val_Z e two n m.

Definition rat_ellipse_conic_raw_e_two_workspace_record_val_Z
  (ws : addr) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_core_add_frame_record_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_after_e_done_frame_record_val_Z
  (ws e_ptr two_ptr : addr) (e : rat_ellipse_val) (two : rat_frac_val)
  (n m : Z) : Assertion := emp.

Definition ellipse_e_left_core_record_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_e_seed_num_deg_val_Z n m)
    (ellipse_raw_e_seed_den_deg_val_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_e_left_core_record_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_e_seed_num_deg_val_Z n m)
    (ellipse_raw_e_seed_den_deg_val_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_e_right_core_record_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_e_seed_num_deg_val_Z n m)
    (ellipse_raw_e_seed_den_deg_val_Z n m)
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition ellipse_e_right_core_record_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_e_seed_num_deg_val_Z n m)
    (ellipse_raw_e_seed_den_deg_val_Z n m)
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition ellipse_e_core_sum_record_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (ellipse_e_left_core_record_num_deg_Z n m)
    (ellipse_e_left_core_record_den_deg_Z n m)
    (ellipse_e_right_core_record_num_deg_Z n m)
    (ellipse_e_right_core_record_den_deg_Z n m).

Definition ellipse_e_core_sum_record_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (ellipse_e_left_core_record_num_deg_Z n m)
    (ellipse_e_left_core_record_den_deg_Z n m)
    (ellipse_e_right_core_record_num_deg_Z n m)
    (ellipse_e_right_core_record_den_deg_Z n m).

Definition ellipse_raw_e_record_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_e_core_sum_record_num_deg_Z n m)
    (ellipse_e_core_sum_record_den_deg_Z n m) n m.

Definition ellipse_raw_e_record_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_e_core_sum_record_num_deg_Z n m)
    (ellipse_e_core_sum_record_den_deg_Z n m) n m.

Definition rat_ellipse_dir_norm_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_add_val
    (rat_frac_square_val (rev_dir_x e))
    (rat_frac_square_val (rev_dir_y e)).

Definition ellipse_dir_norm_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_dir_norm_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_dir_norm2_num_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_num_deg_Z
    (ellipse_dir_norm_num_deg_Z n m)
    (ellipse_dir_norm_den_deg_Z n m).

Definition ellipse_dir_norm2_den_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_den_deg_Z
    (ellipse_dir_norm_num_deg_Z n m)
    (ellipse_dir_norm_den_deg_Z n m).

Definition rat_ellipse_dir_norm2_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_square_val (rat_ellipse_dir_norm_val_Z e n m).

Definition ellipse_real2_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (rat_frac_square_val (rev_real_scale e)).

Definition ellipse_real2_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (rat_frac_square_val (rev_real_scale e)).

Definition ellipse_center_cross2_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (rat_frac_square_val (rat_ellipse_center_cross_val_Z e n m)).

Definition ellipse_center_cross2_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (rat_frac_square_val (rat_ellipse_center_cross_val_Z e n m)).

Definition ellipse_dir_norm2_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (rat_ellipse_dir_norm2_val_Z e n m).

Definition ellipse_dir_norm2_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (rat_ellipse_dir_norm2_val_Z e n m).

Definition ellipse_neg_center_dot2_num_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_num_deg_Z
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_neg_center_dot2_den_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_den_deg_Z
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_center_cross2_num_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_num_deg_Z
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition ellipse_center_cross2_den_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_den_deg_Z
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition ellipse_raw_f_left1_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (ellipse_neg_center_dot2_num_deg_Z n m)
    (ellipse_neg_center_dot2_den_deg_Z n m).

Definition ellipse_raw_f_left1_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (ellipse_neg_center_dot2_num_deg_Z n m)
    (ellipse_neg_center_dot2_den_deg_Z n m).

Definition ellipse_raw_f_left2_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (ellipse_center_cross2_num_deg_Z n m)
    (ellipse_center_cross2_den_deg_Z n m).

Definition ellipse_raw_f_left2_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (ellipse_center_cross2_num_deg_Z n m)
    (ellipse_center_cross2_den_deg_Z n m).

Definition ellipse_raw_f_left_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (ellipse_raw_f_left1_num_deg_Z n m)
    (ellipse_raw_f_left1_den_deg_Z n m)
    (ellipse_raw_f_left2_num_deg_Z n m)
    (ellipse_raw_f_left2_den_deg_Z n m).

Definition ellipse_raw_f_left_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (ellipse_raw_f_left1_num_deg_Z n m)
    (ellipse_raw_f_left1_den_deg_Z n m)
    (ellipse_raw_f_left2_num_deg_Z n m)
    (ellipse_raw_f_left2_den_deg_Z n m).

Definition ellipse_raw_f_scale_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_raw_f_scale_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_raw_f_tail_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_f_scale_num_deg_Z n m)
    (ellipse_raw_f_scale_den_deg_Z n m)
    (ellipse_dir_norm2_num_deg_Z n m)
    (ellipse_dir_norm2_den_deg_Z n m).

Definition ellipse_raw_f_tail_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_f_scale_num_deg_Z n m)
    (ellipse_raw_f_scale_den_deg_Z n m)
    (ellipse_dir_norm2_num_deg_Z n m)
    (ellipse_dir_norm2_den_deg_Z n m).

Definition ellipse_raw_f_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (ellipse_raw_f_left_num_deg_Z n m)
    (ellipse_raw_f_left_den_deg_Z n m)
    (ellipse_raw_f_tail_num_deg_Z n m)
    (ellipse_raw_f_tail_den_deg_Z n m).

Definition ellipse_raw_f_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (ellipse_raw_f_left_num_deg_Z n m)
    (ellipse_raw_f_left_den_deg_Z n m)
    (ellipse_raw_f_tail_num_deg_Z n m)
    (ellipse_raw_f_tail_den_deg_Z n m).

Definition ellipse_raw_f_left1_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (rat_frac_square_val (rev_imag_scale e))
    (rat_frac_square_val (rat_ellipse_neg_center_dot_val_Z e n m)).

Definition ellipse_raw_f_left2_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (rat_frac_square_val (rev_real_scale e))
    (rat_frac_square_val (rat_ellipse_center_cross_val_Z e n m)).

Definition ellipse_raw_f_left_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_add_val
    (ellipse_raw_f_left1_val_Z e n m)
    (ellipse_raw_f_left2_val_Z e n m).

Definition ellipse_raw_f_scale_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (rat_frac_square_val (rev_real_scale e))
    (rat_frac_square_val (rev_imag_scale e)).

Definition ellipse_raw_f_tail_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (ellipse_raw_f_scale_val_Z e n m)
    (rat_ellipse_dir_norm2_val_Z e n m).

Definition ellipse_raw_f_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_sub_val
    (ellipse_raw_f_left_val_Z e n m)
    (ellipse_raw_f_tail_val_Z e n m).

Definition ellipse_raw_a_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  let real2 := rat_frac_square_val (rev_real_scale e) in
  let imag2 := rat_frac_square_val (rev_imag_scale e) in
  let dir_x2 := rat_frac_square_val (rev_dir_x e) in
  let dir_y2 := rat_frac_square_val (rev_dir_y e) in
  rat_frac_add_val
    (rat_frac_mul_val imag2 dir_x2)
    (rat_frac_mul_val real2 dir_y2).

Definition ellipse_raw_b_base_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_raw_b_base_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_raw_b_scaled_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_b_base_num_deg_Z n m)
    (ellipse_raw_b_base_den_deg_Z n m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m).

Definition ellipse_raw_b_scaled_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_b_base_num_deg_Z n m)
    (ellipse_raw_b_base_den_deg_Z n m)
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m).

Definition ellipse_raw_b_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_b_scaled_num_deg_Z n m)
    (ellipse_raw_b_scaled_den_deg_Z n m) n m.

Definition ellipse_raw_b_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_b_scaled_num_deg_Z n m)
    (ellipse_raw_b_scaled_den_deg_Z n m) n m.

Definition ellipse_raw_b_base_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_sub_val
    (rat_frac_square_val (rev_imag_scale e))
    (rat_frac_square_val (rev_real_scale e)).

Definition ellipse_raw_b_core_val_Z
  (e : rat_ellipse_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val
    (ellipse_raw_b_base_val_Z e n m)
    (rat_frac_mul_val (rev_dir_x e) (rev_dir_y e)).

Definition ellipse_raw_b_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : rat_frac_val :=
  rat_frac_mul_val (ellipse_raw_b_core_val_Z e n m) two.

Definition rat_ellipse_conic_raw_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : rat_conic_val :=
  let real2 := rat_frac_square_val (rev_real_scale e) in
  let imag2 := rat_frac_square_val (rev_imag_scale e) in
  let dir_x2 := rat_frac_square_val (rev_dir_x e) in
  let dir_y2 := rat_frac_square_val (rev_dir_y e) in
  let dir_xy := rat_frac_mul_val (rev_dir_x e) (rev_dir_y e) in
  let center_dot_neg := rat_ellipse_neg_center_dot_val_Z e n m in
  let center_cross := rat_ellipse_center_cross_val_Z e n m in
  let raw_c :=
      rat_frac_add_val
        (rat_frac_mul_val imag2 dir_y2)
        (rat_frac_mul_val real2 dir_x2) in
  let raw_d :=
      rat_frac_sub_val
        (rat_frac_mul_val
          (rat_frac_mul_val
            (rat_frac_mul_val imag2 (rev_dir_x e))
            center_dot_neg)
          two)
        (rat_frac_mul_val
          (rat_frac_mul_val
            (rat_frac_mul_val real2 (rev_dir_y e))
            center_cross)
          two) in
  mk_rat_conic_val
    (ellipse_raw_a_val_Z e n m)
    (ellipse_raw_b_val_Z e two n m)
    raw_c raw_d
    (ellipse_raw_e_val_Z e two n m)
    (ellipse_raw_f_val_Z e n m).

Definition ellipse_raw_f_left1_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (ellipse_raw_f_left1_val_Z e n m).

Definition ellipse_raw_f_left1_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (ellipse_raw_f_left1_val_Z e n m).

Definition ellipse_raw_f_left2_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (ellipse_raw_f_left2_val_Z e n m).

Definition ellipse_raw_f_left2_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (ellipse_raw_f_left2_val_Z e n m).

Definition ellipse_raw_f_left_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (ellipse_raw_f_left_val_Z e n m).

Definition ellipse_raw_f_left_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (ellipse_raw_f_left_val_Z e n m).

Definition ellipse_raw_f_scale_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (ellipse_raw_f_scale_val_Z e n m).

Definition ellipse_raw_f_scale_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (ellipse_raw_f_scale_val_Z e n m).

Definition ellipse_raw_f_tail_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (ellipse_raw_f_tail_val_Z e n m).

Definition ellipse_raw_f_tail_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (ellipse_raw_f_tail_val_Z e n m).

Definition ellipse_raw_f_num_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_num (ellipse_raw_f_val_Z e n m).

Definition ellipse_raw_f_den_val_Z
  (e : rat_ellipse_val) (n m : Z) : list Z :=
  rfv_den (ellipse_raw_f_val_Z e n m).

Definition rat_ellipse_conic_raw_f_ready_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop :=
  rat_frac_mul_call_ready_Z
    (rat_frac_square_val (rev_imag_scale e))
    (rat_frac_square_val (rat_ellipse_neg_center_dot_val_Z e n m)) /\
  rat_frac_mul_call_ready_Z
    (rat_frac_square_val (rev_real_scale e))
    (rat_frac_square_val (rat_ellipse_center_cross_val_Z e n m)) /\
  rat_frac_add_call_ready_Z
    (ellipse_raw_f_left1_val_Z e n m)
    (ellipse_raw_f_left2_val_Z e n m) /\
  rat_frac_mul_call_ready_Z
    (rat_frac_square_val (rev_real_scale e))
    (rat_frac_square_val (rev_imag_scale e)) /\
  rat_frac_mul_call_ready_Z
    (ellipse_raw_f_scale_val_Z e n m)
    (rat_ellipse_dir_norm2_val_Z e n m) /\
  rat_frac_sub_call_ready_Z
    (ellipse_raw_f_left_val_Z e n m)
    (ellipse_raw_f_tail_val_Z e n m).

Definition rat_ellipse_conic_raw_f_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_ready_legacy_disabled_val_Z
  (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Prop := True.

Definition rat_ellipse_conic_raw_f_workspace_legacy_disabled_val_Z
  (ws : addr) (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_left1_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_left2_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_left_add_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_scale_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_tail_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_final_workspace_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_left1_call_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_left1_direct_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_left2_direct_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_left_add_direct_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_left_add_call_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_scale_call_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_tail_call_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_f_final_call_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (n m : Z) : Assertion := emp.

Definition rat_ellipse_conic_raw_pre_resources_val_Z
  (ws : addr) (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Assertion :=
  emp.

Definition rat_ellipse_conic_raw_result_frame_val_Z
  (ws : addr) (e : rat_ellipse_val) (two : rat_frac_val) (n m : Z) : Assertion :=
  emp.

#[global] Hint Unfold
  rat_frac_store_at_Z
  rat_frac_store_exists_Z
  rat_point_store_at_Z
  rat_point_store_exists_Z
  rat_line_store_at_Z
  rat_line_store_exists_Z
  rat_angle_store_at_Z
  rat_angle_store_exists_Z
  rat_conic_store_at_Z
  rat_ellipse_store_at_Z
  : rat_geo_record_unfold.
