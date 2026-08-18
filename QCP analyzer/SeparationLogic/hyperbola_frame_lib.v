Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Reals.Reals.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_model.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_ops_lib rat_poly_extra_lib.
Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Definition rat_poly_binary_workspace_undef_exists_Z
  (ws : addr) (target_num_deg target_den_deg tmp_len : Z) : Assertion :=
  EX lhs_num : addr, EX lhs_den : addr,
  EX rhs_num : addr, EX rhs_den : addr,
  EX sub_tmp1 : addr, EX sub_tmp2 : addr,
  EX old_lhs_num_deg : Z, EX old_lhs_den_deg : Z,
  EX old_rhs_num_deg : Z, EX old_rhs_den_deg : Z,
    rat_poly_store_undef_Z
      (&(ws # "rat_poly_binary_workspace" ->ₛ"lhs"))
      lhs_num lhs_den
      old_lhs_num_deg old_lhs_den_deg
      target_num_deg target_den_deg **
    rat_poly_store_undef_Z
      (&(ws # "rat_poly_binary_workspace" ->ₛ"rhs"))
      rhs_num rhs_den
      old_rhs_num_deg old_rhs_den_deg
      target_num_deg target_den_deg **
    &(ws # "rat_poly_binary_workspace" ->ₛ"sub_tmp1") # Ptr |-> sub_tmp1 **
    &(ws # "rat_poly_binary_workspace" ->ₛ"sub_tmp2") # Ptr |-> sub_tmp2 **
    IntArray.undef_full sub_tmp1 tmp_len **
    IntArray.undef_full sub_tmp2 tmp_len.

Definition rat_poly_undef_exists_Z
  (p : addr) (num_cap den_cap : Z) : Assertion :=
  EX num_ptr : addr, EX den_ptr : addr,
  EX old_num_deg : Z, EX old_den_deg : Z,
    rat_poly_store_undef_Z
      p num_ptr den_ptr old_num_deg old_den_deg num_cap den_cap.

Definition rat_poly_store_exists_Z (p : addr) : Assertion :=
  EX num_ptr : addr, EX den_ptr : addr,
  EX num_deg : Z, EX den_deg : Z,
  EX num : list Z, EX den : list Z,
    rat_poly_store_Z p num_ptr den_ptr num_deg den_deg num den.

Definition rat_poly_store_value_exists_Z
  (p : addr) (num_deg den_deg : Z) (num den : list Z) : Assertion :=
  EX num_ptr : addr, EX den_ptr : addr,
    rat_poly_store_Z p num_ptr den_ptr num_deg den_deg num den.

Definition rat_poly_binary_workspace_core_undef_exists_Z
  (ws : addr) (target_num_deg target_den_deg : Z) : Assertion :=
  EX lhs_num : addr, EX lhs_den : addr,
  EX rhs_num : addr, EX rhs_den : addr,
  EX old_lhs_num_deg : Z, EX old_lhs_den_deg : Z,
  EX old_rhs_num_deg : Z, EX old_rhs_den_deg : Z,
    rat_poly_store_undef_Z
      (&(ws # "rat_poly_binary_workspace" ->ₛ"lhs"))
      lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
      target_num_deg target_den_deg **
    rat_poly_store_undef_Z
      (&(ws # "rat_poly_binary_workspace" ->ₛ"rhs"))
      rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
      target_num_deg target_den_deg.

Definition rat_poly_binary_workspace_tmp_undef_exists_Z
  (ws : addr) (target_num_deg target_den_deg tmp_len : Z) : Assertion :=
  EX sub_tmp1 : addr, EX sub_tmp2 : addr,
    rat_poly_binary_workspace_core_undef_exists_Z
      ws target_num_deg target_den_deg **
    &(ws # "rat_poly_binary_workspace" ->ₛ"sub_tmp1") # Ptr |-> sub_tmp1 **
    &(ws # "rat_poly_binary_workspace" ->ₛ"sub_tmp2") # Ptr |-> sub_tmp2 **
    IntArray.undef_full sub_tmp1 tmp_len **
    IntArray.undef_full sub_tmp2 tmp_len.

Definition rat_poly_binary_workspace_core_store_exists_Z
  (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_poly_binary_workspace" ->ₛ"lhs")) **
  rat_poly_store_exists_Z (&(ws # "rat_poly_binary_workspace" ->ₛ"rhs")).

Definition rat_point_undef_exists_Z
  (p : addr)
  (x_num_cap x_den_cap y_num_cap y_den_cap : Z) : Assertion :=
  EX x_num_ptr : addr, EX x_den_ptr : addr,
  EX y_num_ptr : addr, EX y_den_ptr : addr,
  EX old_x_num_deg : Z, EX old_x_den_deg : Z,
  EX old_y_num_deg : Z, EX old_y_den_deg : Z,
    rat_point_store_undef_Z
      p x_num_ptr x_den_ptr y_num_ptr y_den_ptr
      old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg
      x_num_cap x_den_cap y_num_cap y_den_cap.

Definition rp_add_num_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_den_deg_Z am bm - 1.

Definition rp_add_den_deg_Z (_an am _bn bm : Z) : Z :=
  rat_poly_general_den_deg_Z am bm + rat_poly_general_den_deg_Z am bm - 1.

Definition rp_sub_num_deg_Z (an am bn bm : Z) : Z :=
  rp_add_num_deg_Z an am bn bm.

Definition rp_sub_den_deg_Z (an am bn bm : Z) : Z :=
  rp_add_den_deg_Z an am bn bm.

Definition rp_mul_num_deg_Z (an _am bn _bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_num_deg_Z an bn - 1.

Definition rp_mul_den_deg_Z (_an am _bn bm : Z) : Z :=
  rat_poly_general_den_deg_Z am bm + rat_poly_general_den_deg_Z am bm - 1.

Definition rp_div_num_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_den_deg_Z am bm - 1.

Definition rp_div_den_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_den_deg_Z am bm + rat_poly_general_num_deg_Z an bn - 1.

Definition hyperbola_t2_num_Z (t_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z t_num t_num n n.

Definition hyperbola_t2_den_Z (t_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z t_den t_den m m.

Definition hyperbola_one_plus_t2_num_deg_Z (n m : Z) : Z :=
  rp_add_num_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_plus_t2_den_deg_Z (n m : Z) : Z :=
  rp_add_den_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_minus_t2_num_deg_Z (n m : Z) : Z :=
  rp_sub_num_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_minus_t2_den_deg_Z (n m : Z) : Z :=
  rp_sub_den_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_plus_t2_num_Z
  (one_num one_den t_num t_den : list Z) (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    one_num one_den
    (hyperbola_t2_num_Z t_num n) (hyperbola_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_plus_t2_den_Z
  (one_den t_den : list Z) (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    one_den (hyperbola_t2_den_Z t_den m)
    m (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_minus_t2_num_Z
  (one_num one_den t_num t_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    one_num one_den
    (hyperbola_t2_num_Z t_num n) (hyperbola_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_minus_t2_den_Z
  (one_den t_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    one_den (hyperbola_t2_den_Z t_den m)
    m (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_two_t_num_deg_Z (n : Z) : Z := rp_mul_num_deg_Z n 0 n 0.
Definition hyperbola_two_t_den_deg_Z (m : Z) : Z := rp_mul_den_deg_Z 0 m 0 m.

Definition hyperbola_two_t_num_Z (two_num t_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z two_num t_num n n.

Definition hyperbola_two_t_den_Z (two_den t_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z two_den t_den m m.

Definition hyperbola_alpha_num_deg_Z (n m : Z) : Z :=
  rp_div_num_deg_Z
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m).

Definition hyperbola_alpha_den_deg_Z (n m : Z) : Z :=
  rp_div_den_deg_Z
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m).

Definition hyperbola_beta_num_deg_Z (n m : Z) : Z :=
  rp_div_num_deg_Z
    (hyperbola_two_t_num_deg_Z n)
    (hyperbola_two_t_den_deg_Z m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m).

Definition hyperbola_beta_den_deg_Z (n m : Z) : Z :=
  rp_div_den_deg_Z
    (hyperbola_two_t_num_deg_Z n)
    (hyperbola_two_t_den_deg_Z m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m).

Definition hyperbola_param_call_ready_Z
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_square_general_call_ready_Z t_num t_den n m /\
  rat_poly_add_general_call_ready_Z
    one_num one_den
    (hyperbola_t2_num_Z t_num n) (hyperbola_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_sub_general_call_ready_Z
    one_num one_den
    (hyperbola_t2_num_Z t_num n) (hyperbola_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z two_num two_den t_num t_den n m n m /\
  rat_poly_div_general_call_ready_Z
    (hyperbola_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_plus_t2_den_Z one_den t_den n m)
    (hyperbola_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_minus_t2_den_Z one_den t_den n m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m) /\
  rat_poly_div_general_call_ready_Z
    (hyperbola_two_t_num_Z two_num t_num n)
    (hyperbola_two_t_den_Z two_den t_den m)
    (hyperbola_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_minus_t2_den_Z one_den t_den n m)
    (hyperbola_two_t_num_deg_Z n)
    (hyperbola_two_t_den_deg_Z m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_plus_t2_den_Z one_den t_den n m)
    real_num real_den
    (hyperbola_alpha_num_deg_Z n m)
    (hyperbola_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_two_t_num_Z two_num t_num n)
    (hyperbola_two_t_den_Z two_den t_den m)
    imag_num imag_den
    (hyperbola_beta_num_deg_Z n m)
    (hyperbola_beta_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z real_num real_den dir_x_num dir_x_den n m n m /\
  rat_poly_mul_general_call_ready_Z imag_num imag_den dir_y_num dir_y_den n m n m /\
  rat_poly_sub_general_call_ready_Z real_num real_den imag_num imag_den n m n m /\
  rat_poly_add_general_call_ready_Z center_x_num center_x_den real_num real_den n m n m /\
  rat_poly_mul_general_call_ready_Z real_num real_den dir_y_num dir_y_den n m n m /\
  rat_poly_mul_general_call_ready_Z imag_num imag_den dir_x_num dir_x_den n m n m /\
  rat_poly_add_general_call_ready_Z real_num real_den imag_num imag_den n m n m /\
  rat_poly_add_general_call_ready_Z center_y_num center_y_den real_num real_den n m n m.

Definition rat_hyperbola_param_workspace_undef_Z (ws : addr) : Assertion :=
  rat_point_undef_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"out")) 0 0 0 0 **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_plus_t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_minus_t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"two_t")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"beta")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_beta")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"x_shift")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"y_shift")).

Definition rat_hyperbola_param_input_resources_Z (h t one two : addr) : Assertion :=
  rat_poly_store_exists_Z t **
  rat_poly_store_exists_Z one **
  rat_poly_store_exists_Z two **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"y")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"real_scale")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"imag_scale")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_y")).

Definition rat_hyperbola_param_after_t2_workspace_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_plus_t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_minus_t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"two_t")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"beta")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_beta")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"x_shift")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"y_shift")) **
  rat_point_undef_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"out")) 0 0 0 0.

Definition rat_hyperbola_param_after_square_Z (ws t : addr) : Assertion :=
  rat_poly_store_exists_Z t **
  rat_hyperbola_param_after_t2_workspace_Z ws.

Definition rat_hyperbola_param_after_addsub_workspace_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"beta")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_beta")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"x_shift")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"y_shift")) **
  rat_point_undef_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"out")) 0 0 0 0.

Definition rat_hyperbola_param_after_pm_t2_Z (ws one : addr) : Assertion :=
  rat_poly_store_exists_Z one **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_plus_t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_minus_t2")).

Definition rat_hyperbola_param_after_two_t_Z (ws t two : addr) : Assertion :=
  rat_poly_store_exists_Z two **
  rat_poly_store_exists_Z t **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"two_t")).

Definition rat_hyperbola_param_after_alpha_beta_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_plus_t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_minus_t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"two_t")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"beta")).

Definition rat_hyperbola_param_after_x_mul_Z (ws h : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_beta")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_x")).

Definition rat_hyperbola_param_after_x_shift_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"x_shift")).

Definition rat_hyperbola_param_after_out_x_Z (ws h : addr) : Assertion :=
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"x_shift")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"out" .ₛ"x")).

Definition rat_hyperbola_param_after_y_mul_Z (ws h : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_beta")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_y")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_y")).

Definition rat_hyperbola_param_after_y_shift_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"y_shift")).

Definition rat_hyperbola_param_after_scale_mul_Z (ws h : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"beta")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"real_scale")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"imag_scale")) **
  rat_hyperbola_param_after_addsub_workspace_Z ws.

Definition rat_hyperbola_param_after_out_y_Z (ws h : addr) : Assertion :=
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"y")) **
  rat_hyperbola_param_result_workspace_Z ws.

Definition rat_hyperbola_param_result_workspace_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_plus_t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"one_minus_t2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"two_t")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"beta")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_alpha")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_beta")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"real_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"imag_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"x_shift")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"y_shift")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"out" .ₛ"x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ"out" .ₛ"y")).

Definition rat_hyperbola_missed_point_result_workspace_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"real_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"real_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"out" .ₛ"x")) **
  rat_poly_store_exists_Z (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"out" .ₛ"y")).

Definition rat_hyperbola_missed_point_input_resources_Z (h zero : addr) : Assertion :=
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"y")) **
  rat_poly_store_exists_Z zero **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"real_scale")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_y")).

Definition rat_hyperbola_missed_point_after_mul_Z (ws h : addr) : Assertion :=
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"real_scale")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"real_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"real_y")).

Definition rat_hyperbola_missed_point_after_sub_Z (ws h : addr) : Assertion :=
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"y")) **
  rat_hyperbola_missed_point_result_workspace_Z ws.

Definition rat_hyperbola_conic_input_resources_Z (h zero two : addr) : Assertion :=
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"center" .ₛ"y")) **
  rat_poly_store_exists_Z zero **
  rat_poly_store_exists_Z two **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"real_scale")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"imag_scale")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_y")).

Definition rat_hyperbola_conic_raw_pre_resources_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"A")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"B")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"C")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"D")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"E")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"F")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"real2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"imag2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_x2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_y2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_xy")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_norm")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_norm2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_dot_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_dot_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_dot")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"neg_center_dot")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_cross_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_cross_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_cross")).

Definition rat_hyperbola_conic_after_norm_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_raw_pre_resources_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_a_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_a_right")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_b_sum")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_b_base")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_c_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_c_right")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_left_seed")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_left_core")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_right_seed")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_right_core")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_right")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_left_seed")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_left_core")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_right_seed")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_right_core")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_right")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"neg_center_dot2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_cross2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_f_left1")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_f_left2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_f_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_f_scale")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_f_tail")).

Definition rat_hyperbola_conic_after_dir_norm_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_x2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_y2")) **
  rat_hyperbola_conic_after_norm_Z ws.

Definition rat_hyperbola_conic_after_dir_norm2_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_norm")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_norm2")).

Definition rat_hyperbola_conic_after_dot_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_norm_Z ws.

Definition rat_hyperbola_conic_after_dot_mul_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_dot_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_dot_y")) **
  rat_hyperbola_conic_after_dot_Z ws.

Definition rat_hyperbola_conic_after_neg_dot_Z (ws zero : addr) : Assertion :=
  rat_poly_store_exists_Z zero **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_dot")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"neg_center_dot")).

Definition rat_hyperbola_conic_after_cross_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_dot_Z ws.

Definition rat_hyperbola_conic_after_cross_mul_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_cross_x")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_cross_y")).

Definition rat_hyperbola_conic_after_cross_sub_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_cross_mul_Z ws **
  rat_hyperbola_conic_after_cross_Z ws.

Definition rat_hyperbola_conic_after_raw_a_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_cross_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "A")).

Definition rat_hyperbola_conic_before_raw_a_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_cross_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_a_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_a_right")).

Definition rat_hyperbola_conic_after_raw_b_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_raw_a_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "B")).

Definition rat_hyperbola_conic_before_raw_b_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_raw_a_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_b_sum")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_b_base")).

Definition rat_hyperbola_conic_after_raw_c_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_raw_b_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "C")).

Definition rat_hyperbola_conic_before_raw_c_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_raw_b_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_c_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_c_right")).

Definition rat_hyperbola_conic_after_raw_d_inputs_Z (ws h : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"imag2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"real2")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"neg_center_dot")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_cross")) **
  rat_hyperbola_conic_after_raw_c_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_left_seed")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_left_core")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_right_seed")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_right_core")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_d_right")).

Definition rat_hyperbola_conic_after_raw_d_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_raw_c_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "D")).

Definition rat_hyperbola_conic_after_raw_e_inputs_Z (ws h : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"imag2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"real2")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_x")) **
  rat_poly_store_exists_Z (&(h # "rat_hyperbola" ->ₛ"dir_y")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"neg_center_dot")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_cross")) **
  rat_hyperbola_conic_after_raw_d_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_left_seed")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_left_core")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_right_seed")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_right_core")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw_e_right")).

Definition rat_hyperbola_conic_after_raw_e_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_raw_d_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "E")).

Definition rat_hyperbola_conic_before_raw_f_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_after_raw_e_Z ws **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "neg_center_dot2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_cross2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_f_left1")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_f_left2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_f_left")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_f_scale")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_f_tail")).

Definition rat_hyperbola_conic_before_raw_f_inputs_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"imag2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"real2")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"neg_center_dot")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"center_cross")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"dir_norm2")) **
  rat_hyperbola_conic_before_raw_f_Z ws.

Definition rat_hyperbola_conic_result_Z (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"A")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"B")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"C")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"D")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"E")) **
  rat_poly_store_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ"raw" .ₛ"F")).

Definition rat_hyperbola_conic_coeffs_raw_ready_Z (ws : addr) : Assertion :=
  rat_hyperbola_conic_result_Z ws.
