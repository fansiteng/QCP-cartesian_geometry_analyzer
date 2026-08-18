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
      (&(ws # "rat_poly_binary_workspace" ->ₛ "lhs"))
      lhs_num lhs_den
      old_lhs_num_deg old_lhs_den_deg
      target_num_deg target_den_deg **
    rat_poly_store_undef_Z
      (&(ws # "rat_poly_binary_workspace" ->ₛ "rhs"))
      rhs_num rhs_den
      old_rhs_num_deg old_rhs_den_deg
      target_num_deg target_den_deg **
    &(ws # "rat_poly_binary_workspace" ->ₛ "sub_tmp1") # Ptr |-> sub_tmp1 **
    &(ws # "rat_poly_binary_workspace" ->ₛ "sub_tmp2") # Ptr |-> sub_tmp2 **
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
      (&(ws # "rat_poly_binary_workspace" ->ₛ "lhs"))
      lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
      target_num_deg target_den_deg **
    rat_poly_store_undef_Z
      (&(ws # "rat_poly_binary_workspace" ->ₛ "rhs"))
      rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
      target_num_deg target_den_deg.

Definition rat_poly_binary_workspace_tmp_undef_exists_Z
  (ws : addr) (target_num_deg target_den_deg tmp_len : Z) : Assertion :=
  EX sub_tmp1 : addr, EX sub_tmp2 : addr,
    rat_poly_binary_workspace_core_undef_exists_Z
      ws target_num_deg target_den_deg **
    &(ws # "rat_poly_binary_workspace" ->ₛ "sub_tmp1") # Ptr |-> sub_tmp1 **
    &(ws # "rat_poly_binary_workspace" ->ₛ "sub_tmp2") # Ptr |-> sub_tmp2 **
    IntArray.undef_full sub_tmp1 tmp_len **
    IntArray.undef_full sub_tmp2 tmp_len.

Definition rat_poly_binary_workspace_core_store_exists_Z
  (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "lhs")) **
  rat_poly_store_exists_Z (&(ws # "rat_poly_binary_workspace" ->ₛ "rhs")).

Definition rat_poly_binary_workspace_tmp_store_exists_Z
  (ws : addr) : Assertion :=
  EX sub_tmp1 : addr, EX sub_tmp2 : addr,
  EX tmp_len1 : Z, EX tmp_len2 : Z,
  EX tmp_val1 : list Z, EX tmp_val2 : list Z,
    rat_poly_binary_workspace_core_store_exists_Z ws **
    &(ws # "rat_poly_binary_workspace" ->ₛ "sub_tmp1") # Ptr |-> sub_tmp1 **
    &(ws # "rat_poly_binary_workspace" ->ₛ "sub_tmp2") # Ptr |-> sub_tmp2 **
    IntArray.full sub_tmp1 tmp_len1 tmp_val1 **
    IntArray.full sub_tmp2 tmp_len2 tmp_val2.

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
  rp_sub_num_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_plus_t2_den_deg_Z (n m : Z) : Z :=
  rp_sub_den_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_plus_t2_num_Z
  (one_num one_den t_num t_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    one_num one_den
    (hyperbola_t2_num_Z t_num n) (hyperbola_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_plus_t2_den_Z
  (one_den t_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    one_den (hyperbola_t2_den_Z t_den m)
    m (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_minus_t2_num_deg_Z (n m : Z) : Z :=
  rp_add_num_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_minus_t2_den_deg_Z (n m : Z) : Z :=
  rp_add_den_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_minus_t2_num_Z
  (one_num one_den t_num t_den : list Z) (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    one_num one_den
    (hyperbola_t2_num_Z t_num n) (hyperbola_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_one_minus_t2_den_Z
  (one_den t_den : list Z) (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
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
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m).

Definition hyperbola_alpha_den_deg_Z (n m : Z) : Z :=
  rp_div_den_deg_Z
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m).

Definition hyperbola_alpha_num_Z
  (one_num one_den t_num t_den : list Z) (n m : Z) : list Z :=
  rat_poly_div_general_num_Z
    (hyperbola_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_plus_t2_den_Z one_den t_den n m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m).

Definition hyperbola_alpha_den_Z
  (one_den t_den one_num t_num : list Z) (n m : Z) : list Z :=
  rat_poly_div_general_den_Z
    (hyperbola_one_minus_t2_den_Z one_den t_den n m)
    (hyperbola_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m).

Definition hyperbola_beta_num_Z
  (two_num two_den t_num t_den one_num one_den : list Z) (n m : Z) : list Z :=
  rat_poly_div_general_num_Z
    (hyperbola_two_t_num_Z two_num t_num n)
    (hyperbola_one_plus_t2_den_Z one_den t_den n m)
    (hyperbola_two_t_num_deg_Z n)
    (hyperbola_two_t_den_deg_Z m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m).

Definition hyperbola_beta_den_Z
  (two_den t_den one_num one_den t_num : list Z) (n m : Z) : list Z :=
  rat_poly_div_general_den_Z
    (hyperbola_two_t_den_Z two_den t_den m)
    (hyperbola_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_two_t_num_deg_Z n)
    (hyperbola_two_t_den_deg_Z m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m).

Definition hyperbola_beta_num_deg_Z (n m : Z) : Z :=
  rp_div_num_deg_Z
    (hyperbola_two_t_num_deg_Z n)
    (hyperbola_two_t_den_deg_Z m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m).

Definition hyperbola_beta_den_deg_Z (n m : Z) : Z :=
  rp_div_den_deg_Z
    (hyperbola_two_t_num_deg_Z n)
    (hyperbola_two_t_den_deg_Z m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m).

Definition hyperbola_real_alpha_num_deg_Z (n m : Z) : Z :=
  rp_mul_num_deg_Z (hyperbola_alpha_num_deg_Z n m) (hyperbola_alpha_den_deg_Z n m) n m.

Definition hyperbola_real_alpha_den_deg_Z (n m : Z) : Z :=
  rp_mul_den_deg_Z (hyperbola_alpha_num_deg_Z n m) (hyperbola_alpha_den_deg_Z n m) n m.

Definition hyperbola_imag_beta_num_deg_Z (n m : Z) : Z :=
  rp_mul_num_deg_Z (hyperbola_beta_num_deg_Z n m) (hyperbola_beta_den_deg_Z n m) n m.

Definition hyperbola_imag_beta_den_deg_Z (n m : Z) : Z :=
  rp_mul_den_deg_Z (hyperbola_beta_num_deg_Z n m) (hyperbola_beta_den_deg_Z n m) n m.

Definition hyperbola_real_alpha_num_Z
  (one_num one_den t_num t_den real_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_alpha_num_Z one_num one_den t_num t_den n m)
    real_num
    (hyperbola_alpha_num_deg_Z n m) n.

Definition hyperbola_real_alpha_den_Z
  (one_den t_den one_num t_num real_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_alpha_den_Z one_den t_den one_num t_num n m)
    real_den
    (hyperbola_alpha_den_deg_Z n m) m.

Definition hyperbola_imag_beta_num_Z
  (two_num two_den t_num t_den one_num one_den imag_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_beta_num_Z two_num two_den t_num t_den one_num one_den n m)
    imag_num
    (hyperbola_beta_num_deg_Z n m) n.

Definition hyperbola_imag_beta_den_Z
  (two_den t_den one_num one_den t_num imag_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_beta_den_Z two_den t_den one_num one_den t_num n m)
    imag_den
    (hyperbola_beta_den_deg_Z n m) m.

Definition hyperbola_real_coord_num_deg_Z (n m : Z) : Z :=
  rp_mul_num_deg_Z (hyperbola_real_alpha_num_deg_Z n m) (hyperbola_real_alpha_den_deg_Z n m) n m.

Definition hyperbola_real_coord_den_deg_Z (n m : Z) : Z :=
  rp_mul_den_deg_Z (hyperbola_real_alpha_num_deg_Z n m) (hyperbola_real_alpha_den_deg_Z n m) n m.

Definition hyperbola_imag_coord_num_deg_Z (n m : Z) : Z :=
  rp_mul_num_deg_Z (hyperbola_imag_beta_num_deg_Z n m) (hyperbola_imag_beta_den_deg_Z n m) n m.

Definition hyperbola_imag_coord_den_deg_Z (n m : Z) : Z :=
  rp_mul_den_deg_Z (hyperbola_imag_beta_num_deg_Z n m) (hyperbola_imag_beta_den_deg_Z n m) n m.

Definition hyperbola_real_coord_num_Z
  (one_num one_den t_num t_den real_num dir_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    dir_num
    (hyperbola_real_alpha_num_deg_Z n m) n.

Definition hyperbola_real_coord_den_Z
  (one_den t_den one_num t_num real_den dir_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_den
    (hyperbola_real_alpha_den_deg_Z n m) m.

Definition hyperbola_imag_coord_num_Z
  (two_num two_den t_num t_den one_num one_den imag_num dir_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    dir_num
    (hyperbola_imag_beta_num_deg_Z n m) n.

Definition hyperbola_imag_coord_den_Z
  (two_den t_den one_num one_den t_num imag_den dir_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_den
    (hyperbola_imag_beta_den_deg_Z n m) m.

Definition hyperbola_shift_num_deg_Z (n m : Z) : Z :=
  rp_add_num_deg_Z
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m).

Definition hyperbola_shift_den_deg_Z (n m : Z) : Z :=
  rp_add_den_deg_Z
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m).

Definition hyperbola_x_shift_num_Z
  (one_num one_den two_num two_den t_num t_den real_num real_den imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    (hyperbola_real_coord_num_Z one_num one_den t_num t_den real_num dir_x_num n m)
    (hyperbola_real_coord_den_Z one_den t_den one_num t_num real_den dir_x_den n m)
    (hyperbola_imag_coord_num_Z
       two_num two_den t_num t_den one_num one_den imag_num dir_y_num n m)
    (hyperbola_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_y_den n m)
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m).

Definition hyperbola_x_shift_den_Z
  (one_den two_den t_den one_num t_num real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    (hyperbola_real_coord_den_Z one_den t_den one_num t_num real_den dir_x_den n m)
    (hyperbola_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_y_den n m)
    (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_den_deg_Z n m).

Definition hyperbola_y_shift_num_Z
  (one_num one_den two_num two_den t_num t_den real_num real_den imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    (hyperbola_real_coord_num_Z one_num one_den t_num t_den real_num dir_y_num n m)
    (hyperbola_real_coord_den_Z one_den t_den one_num t_num real_den dir_y_den n m)
    (hyperbola_imag_coord_num_Z
       two_num two_den t_num t_den one_num one_den imag_num dir_x_num n m)
    (hyperbola_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_x_den n m)
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m).

Definition hyperbola_y_shift_den_Z
  (one_den two_den t_den one_num t_num real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    (hyperbola_real_coord_den_Z one_den t_den one_num t_num real_den dir_y_den n m)
    (hyperbola_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_x_den n m)
    (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_den_deg_Z n m).

Definition hyperbola_out_num_deg_Z (n m : Z) : Z :=
  rp_add_num_deg_Z n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m).

Definition hyperbola_out_den_deg_Z (n m : Z) : Z :=
  rp_add_den_deg_Z n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m).

Definition hyperbola_out_x_num_Z
  (center_x_num center_x_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    center_x_num center_x_den
    (hyperbola_x_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_x_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m).

Definition hyperbola_out_x_den_Z
  (center_x_den one_den two_den t_den one_num t_num
   real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    center_x_den
    (hyperbola_x_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    m (hyperbola_shift_den_deg_Z n m).

Definition hyperbola_out_y_num_Z
  (center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    center_y_num center_y_den
    (hyperbola_y_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_y_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m).

Definition hyperbola_out_y_den_Z
  (center_y_den one_den two_den t_den one_num t_num
   real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    center_y_den
    (hyperbola_y_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    m (hyperbola_shift_den_deg_Z n m).

Definition rat_hyperbola_unit_spec_R
  (alpha_num alpha_den beta_num beta_den : list Z) : Prop :=
  forall x : R,
    ((poly_eval_R alpha_num x * poly_eval_R alpha_num x) *
       (poly_eval_R beta_den x * poly_eval_R beta_den x) +
     (poly_eval_R beta_num x * poly_eval_R beta_num x) *
       (poly_eval_R alpha_den x * poly_eval_R alpha_den x) =
     (poly_eval_R alpha_den x * poly_eval_R alpha_den x) *
       (poly_eval_R beta_den x * poly_eval_R beta_den x))%R.

Definition rat_hyperbola_affine_point_spec_R
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   alpha_num alpha_den beta_num beta_den
   out_x_num out_x_den out_y_num out_y_den : list Z) : Prop :=
  (forall x : R,
      rat_frac_eval_R out_x_num out_x_den x =
        (rat_frac_eval_R center_x_num center_x_den x +
         rat_frac_eval_R real_num real_den x *
         rat_frac_eval_R alpha_num alpha_den x *
         rat_frac_eval_R dir_x_num dir_x_den x -
         rat_frac_eval_R imag_num imag_den x *
         rat_frac_eval_R beta_num beta_den x *
         rat_frac_eval_R dir_y_num dir_y_den x)%R) /\
  (forall x : R,
      rat_frac_eval_R out_y_num out_y_den x =
        (rat_frac_eval_R center_y_num center_y_den x +
         rat_frac_eval_R real_num real_den x *
         rat_frac_eval_R alpha_num alpha_den x *
         rat_frac_eval_R dir_y_num dir_y_den x +
         rat_frac_eval_R imag_num imag_den x *
         rat_frac_eval_R beta_num beta_den x *
         rat_frac_eval_R dir_x_num dir_x_den x)%R).

Definition rat_hyperbola_point_spec_R
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   alpha_num alpha_den beta_num beta_den
   out_x_num out_x_den out_y_num out_y_den : list Z) : Prop :=
  rat_hyperbola_unit_spec_R alpha_num alpha_den beta_num beta_den /\
  rat_hyperbola_affine_point_spec_R
    center_x_num center_x_den center_y_num center_y_den
    real_num real_den imag_num imag_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    alpha_num alpha_den beta_num beta_den
    out_x_num out_x_den out_y_num out_y_den.

Definition rat_hyperbola_param_point_spec_R
  (out_x_num out_x_den out_y_num out_y_den
   center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_hyperbola_point_spec_R
    center_x_num center_x_den center_y_num center_y_den
    real_num real_den imag_num imag_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    (hyperbola_alpha_num_Z one_num one_den t_num t_den n m)
    (hyperbola_alpha_den_Z one_den t_den one_num t_num n m)
    (hyperbola_beta_num_Z two_num two_den t_num t_den one_num one_den n m)
    (hyperbola_beta_den_Z two_den t_den one_num one_den t_num n m)
    out_x_num out_x_den out_y_num out_y_den.

Definition rat_hyperbola_param_constants_spec_R
  (one_num one_den two_num two_den : list Z) : Prop :=
  rat_poly_one_spec_R one_num one_den /\
  rat_poly_two_spec_R two_num two_den.

Definition rat_hyperbola_missed_point_spec_R
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   out_x_num out_x_den out_y_num out_y_den : list Z) : Prop :=
  (forall x : R,
      rat_frac_eval_R out_x_num out_x_den x =
        (rat_frac_eval_R center_x_num center_x_den x -
         rat_frac_eval_R real_num real_den x *
         rat_frac_eval_R dir_x_num dir_x_den x)%R) /\
  (forall x : R,
      rat_frac_eval_R out_y_num out_y_den x =
        (rat_frac_eval_R center_y_num center_y_den x -
         rat_frac_eval_R real_num real_den x *
         rat_frac_eval_R dir_y_num dir_y_den x)%R).

Definition rat_conic_eval_R
  (a_num a_den b_num b_den c_num c_den
   d_num d_den e_num e_den f_num f_den : list Z)
  (x X Y : R) : R :=
  (rat_frac_eval_R a_num a_den x * X * X +
   rat_frac_eval_R b_num b_den x * X * Y +
   rat_frac_eval_R c_num c_den x * Y * Y +
   rat_frac_eval_R d_num d_den x * X +
   rat_frac_eval_R e_num e_den x * Y +
   rat_frac_eval_R f_num f_den x)%R.

Definition rat_conic_point_spec_R
  (a_num a_den b_num b_den c_num c_den
   d_num d_den e_num e_den f_num f_den
   x_num x_den y_num y_den : list Z) : Prop :=
  forall z : R,
    rat_conic_eval_R
      a_num a_den b_num b_den c_num c_den
      d_num d_den e_num e_den f_num f_den z
      (rat_frac_eval_R x_num x_den z)
      (rat_frac_eval_R y_num y_den z) = 0%R.

Definition rat_hyperbola_conic_raw_rhs_R
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (x X Y : R) : R :=
  let cx := rat_frac_eval_R center_x_num center_x_den x in
  let cy := rat_frac_eval_R center_y_num center_y_den x in
  let r := rat_frac_eval_R real_num real_den x in
  let s := rat_frac_eval_R imag_num imag_den x in
  let dx := rat_frac_eval_R dir_x_num dir_x_den x in
  let dy := rat_frac_eval_R dir_y_num dir_y_den x in
  let l1 := (dx * (X - cx) + dy * (Y - cy))%R in
  let l2 := (dx * (Y - cy) - dy * (X - cx))%R in
  let nrm := (dx * dx + dy * dy)%R in
  (s * s * l1 * l1 + r * r * l2 * l2 - r * r * s * s * nrm * nrm)%R.

Definition rat_hyperbola_conic_raw_spec_R
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   a_num a_den b_num b_den c_num c_den
   d_num d_den e_num e_den f_num f_den : list Z) : Prop :=
  forall x X Y : R,
    rat_conic_eval_R
      a_num a_den b_num b_den c_num c_den
      d_num d_den e_num e_den f_num f_den
      x X Y =
    rat_hyperbola_conic_raw_rhs_R
      center_x_num center_x_den center_y_num center_y_den
      real_num real_den imag_num imag_den
      dir_x_num dir_x_den dir_y_num dir_y_den
      x X Y.

Definition hyperbola_square_num_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_num_deg_Z n m.

Definition hyperbola_square_den_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_den_deg_Z n m.

Definition hyperbola_raw_a_num_Z
  (real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    (rat_poly_mul_general_num_Z
       (rat_poly_mul_general_num_Z imag_num imag_num n n)
       (rat_poly_mul_general_num_Z dir_x_num dir_x_num n n)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_mul_general_den_Z
       (rat_poly_mul_general_den_Z imag_den imag_den m m)
       (rat_poly_mul_general_den_Z dir_x_den dir_x_den m m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_num_Z
       (rat_poly_mul_general_num_Z real_num real_num n n)
       (rat_poly_mul_general_num_Z dir_y_num dir_y_num n n)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_mul_general_den_Z
       (rat_poly_mul_general_den_Z real_den real_den m m)
       (rat_poly_mul_general_den_Z dir_y_den dir_y_den m m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)).

Definition hyperbola_raw_a_den_Z
  (real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    (rat_poly_mul_general_den_Z
       (rat_poly_mul_general_den_Z imag_den imag_den m m)
       (rat_poly_mul_general_den_Z dir_x_den dir_x_den m m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_Z
       (rat_poly_mul_general_den_Z real_den real_den m m)
       (rat_poly_mul_general_den_Z dir_y_den dir_y_den m m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)).

Definition hyperbola_raw_a_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)).

Definition hyperbola_raw_a_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)).

Definition hyperbola_raw_b_base_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (hyperbola_square_num_deg_Z n m) (hyperbola_square_den_deg_Z n m)
    (hyperbola_square_num_deg_Z n m) (hyperbola_square_den_deg_Z n m).

Definition hyperbola_raw_b_base_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (hyperbola_square_num_deg_Z n m) (hyperbola_square_den_deg_Z n m)
    (hyperbola_square_num_deg_Z n m) (hyperbola_square_den_deg_Z n m).

Definition hyperbola_dir_xy_num_Z
  (dir_x_num dir_y_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z dir_x_num dir_y_num n n.

Definition hyperbola_dir_xy_den_Z
  (dir_x_den dir_y_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z dir_x_den dir_y_den m m.

Definition hyperbola_dir_xy_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z n m n m.

Definition hyperbola_dir_xy_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z n m n m.

Definition hyperbola_raw_b_scaled_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (hyperbola_raw_b_base_num_deg_Z n m)
    (hyperbola_raw_b_base_den_deg_Z n m)
    (hyperbola_dir_xy_num_deg_Z n m)
    (hyperbola_dir_xy_den_deg_Z n m).

Definition hyperbola_raw_b_scaled_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (hyperbola_raw_b_base_num_deg_Z n m)
    (hyperbola_raw_b_base_den_deg_Z n m)
    (hyperbola_dir_xy_num_deg_Z n m)
    (hyperbola_dir_xy_den_deg_Z n m).

Definition hyperbola_raw_b_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (hyperbola_raw_b_scaled_num_deg_Z n m)
    (hyperbola_raw_b_scaled_den_deg_Z n m) n m.

Definition hyperbola_raw_b_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (hyperbola_raw_b_scaled_num_deg_Z n m)
    (hyperbola_raw_b_scaled_den_deg_Z n m) n m.

Definition hyperbola_center_mul_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z n m n m.

Definition hyperbola_center_mul_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z n m n m.

Definition hyperbola_center_dot_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m)
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m).

Definition hyperbola_center_dot_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m)
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m).

Definition hyperbola_center_dot_num_Z
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    (rat_poly_mul_general_num_Z dir_x_num cx_num n n)
    (rat_poly_mul_general_den_Z dir_x_den cx_den m m)
    (rat_poly_mul_general_num_Z dir_y_num cy_num n n)
    (rat_poly_mul_general_den_Z dir_y_den cy_den m m)
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m)
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m).

Definition hyperbola_center_dot_den_Z
  (cx_den cy_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    (rat_poly_mul_general_den_Z dir_x_den cx_den m m)
    (rat_poly_mul_general_den_Z dir_y_den cy_den m m)
    (hyperbola_center_mul_den_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m).

Definition hyperbola_neg_center_dot_num_Z
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  poly_neg_Z
    (hyperbola_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m).

Definition hyperbola_neg_center_dot_den_Z
  (cx_den cy_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  hyperbola_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m.

Definition hyperbola_imag2_dir_x_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition hyperbola_imag2_dir_x_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition hyperbola_imag2_dir_x_num_Z
  (imag_num dir_x_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    dir_x_num (rat_poly_square_general_num_deg_Z n m) n.

Definition hyperbola_imag2_dir_x_den_Z
  (imag_den dir_x_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (rat_poly_mul_general_den_Z imag_den imag_den m m)
    dir_x_den (rat_poly_square_general_den_deg_Z n m) m.

Definition hyperbola_imag2_dir_y_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition hyperbola_imag2_dir_y_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition hyperbola_imag2_dir_y_num_Z
  (imag_num dir_y_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    dir_y_num (rat_poly_square_general_num_deg_Z n m) n.

Definition hyperbola_imag2_dir_y_den_Z
  (imag_den dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (rat_poly_mul_general_den_Z imag_den imag_den m m)
    dir_y_den (rat_poly_square_general_den_deg_Z n m) m.

Definition hyperbola_center_cross_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m)
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m).

Definition hyperbola_center_cross_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m)
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m).

Definition hyperbola_center_cross_num_Z
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    (rat_poly_mul_general_num_Z dir_y_num cx_num n n)
    (rat_poly_mul_general_den_Z dir_y_den cx_den m m)
    (rat_poly_mul_general_num_Z dir_x_num cy_num n n)
    (rat_poly_mul_general_den_Z dir_x_den cy_den m m)
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m)
    (hyperbola_center_mul_num_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m).

Definition hyperbola_center_cross_den_Z
  (cx_den cy_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    (rat_poly_mul_general_den_Z dir_y_den cx_den m m)
    (rat_poly_mul_general_den_Z dir_x_den cy_den m m)
    (hyperbola_center_mul_den_deg_Z n m)
    (hyperbola_center_mul_den_deg_Z n m).

Definition hyperbola_real2_dir_y_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition hyperbola_real2_dir_y_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition hyperbola_real2_dir_y_num_Z
  (real_num dir_y_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (rat_poly_mul_general_num_Z real_num real_num n n)
    dir_y_num (rat_poly_square_general_num_deg_Z n m) n.

Definition hyperbola_real2_dir_y_den_Z
  (real_den dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (rat_poly_mul_general_den_Z real_den real_den m m)
    dir_y_den (rat_poly_square_general_den_deg_Z n m) m.

Definition hyperbola_real2_dir_x_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition hyperbola_real2_dir_x_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition hyperbola_real2_dir_x_num_Z
  (real_num dir_x_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (rat_poly_mul_general_num_Z real_num real_num n n)
    dir_x_num (rat_poly_square_general_num_deg_Z n m) n.

Definition hyperbola_real2_dir_x_den_Z
  (real_den dir_x_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (rat_poly_mul_general_den_Z real_den real_den m m)
    dir_x_den (rat_poly_square_general_den_deg_Z n m) m.

Definition hyperbola_raw_d_core_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (hyperbola_imag2_dir_x_num_deg_Z n m)
    (hyperbola_imag2_dir_x_den_deg_Z n m)
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m).

Definition hyperbola_raw_d_core_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (hyperbola_imag2_dir_x_num_deg_Z n m)
    (hyperbola_imag2_dir_x_den_deg_Z n m)
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m).

Definition hyperbola_raw_d_left_core_num_Z
  (cx_num cx_den cy_num cy_den
   imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_imag2_dir_x_num_Z imag_num dir_x_num n m)
    (hyperbola_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_imag2_dir_x_num_deg_Z n m)
    (hyperbola_center_dot_num_deg_Z n m).

Definition hyperbola_raw_d_left_core_den_Z
  (cx_den cy_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_imag2_dir_x_den_Z imag_den dir_x_den n m)
    (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_imag2_dir_x_den_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m).

Definition hyperbola_raw_d_right_core_num_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_real2_dir_y_num_Z real_num dir_y_num n m)
    (hyperbola_center_cross_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_real2_dir_y_num_deg_Z n m)
    (hyperbola_center_cross_num_deg_Z n m).

Definition hyperbola_raw_d_right_core_den_Z
  (cx_den cy_den real_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_real2_dir_y_den_Z real_den dir_y_den n m)
    (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_real2_dir_y_den_deg_Z n m)
    (hyperbola_center_cross_den_deg_Z n m).

Definition hyperbola_raw_d_term_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (hyperbola_raw_d_core_num_deg_Z n m)
    (hyperbola_raw_d_core_den_deg_Z n m) n m.

Definition hyperbola_raw_d_term_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (hyperbola_raw_d_core_num_deg_Z n m)
    (hyperbola_raw_d_core_den_deg_Z n m) n m.

Definition hyperbola_raw_d_left_num_Z
  (cx_num cx_den cy_num cy_den
   imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den
   two_num : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_raw_d_left_core_num_Z
       cx_num cx_den cy_num cy_den
       imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    two_num (hyperbola_raw_d_core_num_deg_Z n m) n.

Definition hyperbola_raw_d_left_den_Z
  (cx_den cy_den imag_den dir_x_den dir_y_den two_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_raw_d_left_core_den_Z
       cx_den cy_den imag_den dir_x_den dir_y_den n m)
    two_den (hyperbola_raw_d_core_den_deg_Z n m) m.

Definition hyperbola_raw_d_right_num_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den
   two_num : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_raw_d_right_core_num_Z
       cx_num cx_den cy_num cy_den
       real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    two_num (hyperbola_raw_d_core_num_deg_Z n m) n.

Definition hyperbola_raw_d_right_den_Z
  (cx_den cy_den real_den dir_x_den dir_y_den two_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_raw_d_right_core_den_Z
       cx_den cy_den real_den dir_x_den dir_y_den n m)
    two_den (hyperbola_raw_d_core_den_deg_Z n m) m.

Definition hyperbola_raw_d_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (hyperbola_raw_d_term_num_deg_Z n m)
    (hyperbola_raw_d_term_den_deg_Z n m)
    (hyperbola_raw_d_term_num_deg_Z n m)
    (hyperbola_raw_d_term_den_deg_Z n m).

Definition hyperbola_raw_d_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (hyperbola_raw_d_term_num_deg_Z n m)
    (hyperbola_raw_d_term_den_deg_Z n m)
    (hyperbola_raw_d_term_num_deg_Z n m)
    (hyperbola_raw_d_term_den_deg_Z n m).

Definition rat_hyperbola_conic_raw_d_ready_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den two_num two_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    (rat_poly_mul_general_den_Z imag_den imag_den m m)
    (rat_poly_mul_general_num_Z
       (hyperbola_neg_center_dot_num_Z
          cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
       (hyperbola_neg_center_dot_num_Z
          cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
       (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_num_deg_Z n m))
    (rat_poly_mul_general_den_Z
       (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
       (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
       (hyperbola_center_dot_den_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))
    (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) /\
  rat_poly_mul_general_call_ready_Z
    (rat_poly_mul_general_num_Z real_num real_num n n)
    (rat_poly_mul_general_den_Z real_den real_den m m)
    dir_y_num dir_y_den
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_imag2_dir_x_num_Z imag_num dir_x_num n m)
    (hyperbola_imag2_dir_x_den_Z imag_den dir_x_den n m)
    (hyperbola_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_imag2_dir_x_num_deg_Z n m)
    (hyperbola_imag2_dir_x_den_deg_Z n m)
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_real2_dir_y_num_Z real_num dir_y_num n m)
    (hyperbola_real2_dir_y_den_Z real_den dir_y_den n m)
    (hyperbola_center_cross_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_real2_dir_y_num_deg_Z n m)
    (hyperbola_real2_dir_y_den_deg_Z n m)
    (hyperbola_center_cross_num_deg_Z n m)
    (hyperbola_center_cross_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_raw_d_left_core_num_Z
       cx_num cx_den cy_num cy_den
       imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_raw_d_left_core_den_Z
       cx_den cy_den imag_den dir_x_den dir_y_den n m)
    two_num two_den
    (hyperbola_raw_d_core_num_deg_Z n m)
    (hyperbola_raw_d_core_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_raw_d_right_core_num_Z
       cx_num cx_den cy_num cy_den
       real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_raw_d_right_core_den_Z
       cx_den cy_den real_den dir_x_den dir_y_den n m)
    two_num two_den
    (hyperbola_raw_d_core_num_deg_Z n m)
    (hyperbola_raw_d_core_den_deg_Z n m) n m /\
  rat_poly_sub_general_call_ready_Z
    (hyperbola_raw_d_left_num_Z
       cx_num cx_den cy_num cy_den
       imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den
       two_num n m)
    (hyperbola_raw_d_left_den_Z
       cx_den cy_den imag_den dir_x_den dir_y_den two_den n m)
    (hyperbola_raw_d_right_num_Z
       cx_num cx_den cy_num cy_den
       real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den
       two_num n m)
    (hyperbola_raw_d_right_den_Z
       cx_den cy_den real_den dir_x_den dir_y_den two_den n m)
    (hyperbola_raw_d_term_num_deg_Z n m)
    (hyperbola_raw_d_term_den_deg_Z n m)
    (hyperbola_raw_d_term_num_deg_Z n m)
    (hyperbola_raw_d_term_den_deg_Z n m).

Definition rat_hyperbola_conic_raw_d_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den two_num two_den : list Z)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "neg_center_dot"))
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m)
    (hyperbola_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_cross"))
    (hyperbola_center_cross_num_deg_Z n m)
    (hyperbola_center_cross_den_deg_Z n m)
    (hyperbola_center_cross_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_d_left_seed"))
    (rat_poly_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (rat_poly_square_general_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_d_left_seed"))
    (hyperbola_imag2_dir_x_num_deg_Z n m)
    (hyperbola_imag2_dir_x_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_d_left_core"))
    (rat_poly_general_num_deg_Z
       (hyperbola_imag2_dir_x_num_deg_Z n m)
       (hyperbola_center_dot_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_imag2_dir_x_den_deg_Z n m)
       (hyperbola_center_dot_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_d_left_core"))
    (hyperbola_raw_d_core_num_deg_Z n m)
    (hyperbola_raw_d_core_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_d_left_two"))
    (rat_poly_general_num_deg_Z (hyperbola_raw_d_core_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_raw_d_core_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_d_left"))
    (hyperbola_raw_d_term_num_deg_Z n m)
    (hyperbola_raw_d_term_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_d_right_seed"))
    (rat_poly_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (rat_poly_square_general_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_d_right_seed"))
    (hyperbola_real2_dir_y_num_deg_Z n m)
    (hyperbola_real2_dir_y_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_d_right_core"))
    (rat_poly_general_num_deg_Z
       (hyperbola_real2_dir_y_num_deg_Z n m)
       (hyperbola_center_cross_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_real2_dir_y_den_deg_Z n m)
       (hyperbola_center_cross_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_d_right_core"))
    (hyperbola_raw_d_core_num_deg_Z n m)
    (hyperbola_raw_d_core_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_d_right_two"))
    (rat_poly_general_num_deg_Z (hyperbola_raw_d_core_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_raw_d_core_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_d_right"))
    (hyperbola_raw_d_term_num_deg_Z n m)
    (hyperbola_raw_d_term_den_deg_Z n m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_raw_d"))
    (rat_poly_general_num_deg_Z
       (hyperbola_raw_d_term_num_deg_Z n m)
       (hyperbola_raw_d_term_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_raw_d_term_den_deg_Z n m)
       (hyperbola_raw_d_term_den_deg_Z n m))
    (hyperbola_raw_d_num_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "D"))
    (hyperbola_raw_d_num_deg_Z n m)
    (hyperbola_raw_d_den_deg_Z n m).

Definition rat_hyperbola_conic_raw_c_ready_Z
  (real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    (rat_poly_mul_general_den_Z imag_den imag_den m m)
    (rat_poly_mul_general_num_Z dir_y_num dir_y_num n n)
    (rat_poly_mul_general_den_Z dir_y_den dir_y_den m m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (rat_poly_mul_general_num_Z real_num real_num n n)
    (rat_poly_mul_general_den_Z real_den real_den m m)
    (rat_poly_mul_general_num_Z dir_x_num dir_x_num n n)
    (rat_poly_mul_general_den_Z dir_x_den dir_x_den m m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    (rat_poly_mul_general_den_Z imag_den imag_den m m)
    dir_x_num dir_x_den
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    n m /\
  rat_poly_add_general_call_ready_Z
    (rat_poly_mul_general_num_Z
       (rat_poly_mul_general_num_Z imag_num imag_num n n)
       (rat_poly_mul_general_num_Z dir_y_num dir_y_num n n)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_mul_general_den_Z
       (rat_poly_mul_general_den_Z imag_den imag_den m m)
       (rat_poly_mul_general_den_Z dir_y_den dir_y_den m m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_num_Z
       (rat_poly_mul_general_num_Z real_num real_num n n)
       (rat_poly_mul_general_num_Z dir_x_num dir_x_num n n)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_mul_general_den_Z
       (rat_poly_mul_general_den_Z real_den real_den m m)
       (rat_poly_mul_general_den_Z dir_x_den dir_x_den m m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)).

Definition hyperbola_raw_e_left_core_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (hyperbola_imag2_dir_y_num_deg_Z n m)
    (hyperbola_imag2_dir_y_den_deg_Z n m)
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m).

Definition hyperbola_raw_e_left_core_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (hyperbola_imag2_dir_y_num_deg_Z n m)
    (hyperbola_imag2_dir_y_den_deg_Z n m)
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m).

Definition hyperbola_raw_e_left_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (hyperbola_raw_e_left_core_num_deg_Z n m)
    (hyperbola_raw_e_left_core_den_deg_Z n m)
    n m.

Definition hyperbola_raw_e_left_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (hyperbola_raw_e_left_core_num_deg_Z n m)
    (hyperbola_raw_e_left_core_den_deg_Z n m)
    n m.

Definition hyperbola_raw_e_left_core_num_Z
  (cx_num cx_den cy_num cy_den
   imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_imag2_dir_y_num_Z imag_num dir_y_num n m)
    (hyperbola_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_imag2_dir_y_num_deg_Z n m)
    (hyperbola_center_dot_num_deg_Z n m).

Definition hyperbola_raw_e_left_core_den_Z
  (cx_den cy_den imag_den
   dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_imag2_dir_y_den_Z imag_den dir_y_den n m)
    (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_imag2_dir_y_den_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m).

Definition hyperbola_raw_e_left_num_Z
  (cx_num cx_den cy_num cy_den
   imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   two_num : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_raw_e_left_core_num_Z
       cx_num cx_den cy_num cy_den
       imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    two_num
    (hyperbola_raw_e_left_core_num_deg_Z n m)
    n.

Definition hyperbola_raw_e_left_den_Z
  (cx_den cy_den imag_den
   dir_x_den dir_y_den
   two_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_raw_e_left_core_den_Z
       cx_den cy_den imag_den dir_x_den dir_y_den n m)
    two_den
    (hyperbola_raw_e_left_core_den_deg_Z n m)
    m.

Definition hyperbola_raw_e_right_core_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (hyperbola_real2_dir_x_num_deg_Z n m)
    (hyperbola_real2_dir_x_den_deg_Z n m)
    (hyperbola_center_cross_num_deg_Z n m)
    (hyperbola_center_cross_den_deg_Z n m).

Definition hyperbola_raw_e_right_core_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (hyperbola_real2_dir_x_num_deg_Z n m)
    (hyperbola_real2_dir_x_den_deg_Z n m)
    (hyperbola_center_cross_num_deg_Z n m)
    (hyperbola_center_cross_den_deg_Z n m).

Definition hyperbola_raw_e_right_core_num_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_real2_dir_x_num_Z real_num dir_x_num n m)
    (hyperbola_center_cross_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_real2_dir_x_num_deg_Z n m)
    (hyperbola_center_cross_num_deg_Z n m).

Definition hyperbola_raw_e_right_core_den_Z
  (cx_den cy_den real_den
   dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_real2_dir_x_den_Z real_den dir_x_den n m)
    (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_real2_dir_x_den_deg_Z n m)
    (hyperbola_center_cross_den_deg_Z n m).

Definition rat_hyperbola_conic_raw_e_right_ready_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   two_num two_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    (hyperbola_raw_e_right_core_num_Z
       cx_num cx_den cy_num cy_den
       real_num real_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_raw_e_right_core_den_Z
       cx_den cy_den real_den dir_x_den dir_y_den n m)
    two_num two_den
    (hyperbola_raw_e_right_core_num_deg_Z n m)
    (hyperbola_raw_e_right_core_den_deg_Z n m)
    n m.

Definition hyperbola_raw_e_right_num_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   two_num : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_raw_e_right_core_num_Z
       cx_num cx_den cy_num cy_den
       real_num real_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    two_num
    (hyperbola_raw_e_right_core_num_deg_Z n m)
    n.

Definition hyperbola_raw_e_right_den_Z
  (cx_den cy_den real_den
   dir_x_den dir_y_den
   two_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_raw_e_right_core_den_Z
       cx_den cy_den real_den dir_x_den dir_y_den n m)
    two_den
    (hyperbola_raw_e_right_core_den_deg_Z n m)
    m.

Definition hyperbola_raw_e_right_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (hyperbola_raw_e_right_core_num_deg_Z n m)
    (hyperbola_raw_e_right_core_den_deg_Z n m)
    n m.

Definition hyperbola_raw_e_right_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (hyperbola_raw_e_right_core_num_deg_Z n m)
    (hyperbola_raw_e_right_core_den_deg_Z n m)
    n m.

Definition rat_hyperbola_conic_raw_e_add_ready_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   two_num two_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_add_general_call_ready_Z
    (hyperbola_raw_e_left_num_Z
       cx_num cx_den cy_num cy_den
       imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den
       two_num n m)
    (hyperbola_raw_e_left_den_Z
       cx_den cy_den imag_den dir_x_den dir_y_den
       two_den n m)
    (hyperbola_raw_e_right_num_Z
       cx_num cx_den cy_num cy_den
       real_num real_den
       dir_x_num dir_x_den dir_y_num dir_y_den
       two_num n m)
    (hyperbola_raw_e_right_den_Z
       cx_den cy_den real_den dir_x_den dir_y_den
       two_den n m)
    (hyperbola_raw_e_left_num_deg_Z n m)
    (hyperbola_raw_e_left_den_deg_Z n m)
    (hyperbola_raw_e_right_num_deg_Z n m)
    (hyperbola_raw_e_right_den_deg_Z n m).

Definition hyperbola_raw_e_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (hyperbola_raw_e_left_num_deg_Z n m)
    (hyperbola_raw_e_left_den_deg_Z n m)
    (hyperbola_raw_e_right_num_deg_Z n m)
    (hyperbola_raw_e_right_den_deg_Z n m).

Definition hyperbola_raw_e_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (hyperbola_raw_e_left_num_deg_Z n m)
    (hyperbola_raw_e_left_den_deg_Z n m)
    (hyperbola_raw_e_right_num_deg_Z n m)
    (hyperbola_raw_e_right_den_deg_Z n m).

Definition rat_hyperbola_conic_raw_e_add_resources_Z
  (ws : addr) (n m : Z) : Assertion :=
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_add_raw_e"))
    (rat_poly_general_num_deg_Z
       (hyperbola_raw_e_left_num_deg_Z n m)
       (hyperbola_raw_e_right_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_raw_e_left_den_deg_Z n m)
       (hyperbola_raw_e_right_den_deg_Z n m))
    (hyperbola_raw_e_num_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "E"))
    (hyperbola_raw_e_num_deg_Z n m)
    (hyperbola_raw_e_den_deg_Z n m).

Definition rat_hyperbola_conic_raw_f_square_dot_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
  “rat_poly_square_general_call_ready_Z
      (hyperbola_neg_center_dot_num_Z
         cx_num cx_den cy_num cy_den
         dir_x_num dir_x_den dir_y_num dir_y_den n m)
      (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
      (hyperbola_center_dot_num_deg_Z n m)
      (hyperbola_center_dot_den_deg_Z n m) ”&&
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_square_neg_center"))
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "neg_center_dot"))
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m)
    (hyperbola_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "neg_center_dot2"))
    (rat_poly_square_general_num_deg_Z
       (hyperbola_center_dot_num_deg_Z n m)
       (hyperbola_center_dot_den_deg_Z n m))
    (rat_poly_square_general_den_deg_Z
       (hyperbola_center_dot_num_deg_Z n m)
       (hyperbola_center_dot_den_deg_Z n m)).

Definition rat_hyperbola_conic_raw_f_square_cross_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
  “rat_poly_square_general_call_ready_Z
      (hyperbola_center_cross_num_Z
         cx_num cx_den cy_num cy_den
         dir_x_num dir_x_den dir_y_num dir_y_den n m)
      (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
      (hyperbola_center_cross_num_deg_Z n m)
      (hyperbola_center_cross_den_deg_Z n m) ”&&
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_square_center_cross"))
    (hyperbola_center_cross_num_deg_Z n m)
    (hyperbola_center_cross_den_deg_Z n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_cross"))
    (hyperbola_center_cross_num_deg_Z n m)
    (hyperbola_center_cross_den_deg_Z n m)
    (hyperbola_center_cross_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_cross2"))
    (rat_poly_square_general_num_deg_Z
       (hyperbola_center_cross_num_deg_Z n m)
       (hyperbola_center_cross_den_deg_Z n m))
    (rat_poly_square_general_den_deg_Z
       (hyperbola_center_cross_num_deg_Z n m)
       (hyperbola_center_cross_den_deg_Z n m)).

Definition rat_hyperbola_conic_raw_e_tail_resources_Z
  (ws : addr) (n m : Z) : Assertion :=
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_double_e_right"))
    (rat_poly_general_num_deg_Z (hyperbola_raw_e_right_core_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_raw_e_right_core_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "tmp6"))
    (hyperbola_raw_e_right_num_deg_Z n m)
    (hyperbola_raw_e_right_den_deg_Z n m) **
  rat_hyperbola_conic_raw_e_add_resources_Z ws n m.

Definition rat_hyperbola_conic_raw_e_tail_ready_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   real_num real_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   two_num two_den : list Z)
  (n m : Z) : Assertion :=
  “rat_hyperbola_conic_raw_e_right_ready_Z
      cx_num cx_den cy_num cy_den
      real_num real_den
      dir_x_num dir_x_den dir_y_num dir_y_den
      two_num two_den n m ”&&
  rat_hyperbola_conic_raw_e_tail_resources_Z ws n m.

Definition rat_hyperbola_conic_raw_center_dot_ready_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
  “&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_add_center_dot") <> 0 /\
     &(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_dot") <> 0 /\
     &(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_dot_x") <> 0 /\
     &(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_dot_y") <> 0 /\
     rat_poly_add_general_call_ready_Z
       (rat_poly_mul_general_num_Z dir_x_num cx_num n n)
       (rat_poly_mul_general_den_Z dir_x_den cx_den m m)
       (rat_poly_mul_general_num_Z dir_y_num cy_num n n)
       (rat_poly_mul_general_den_Z dir_y_den cy_den m m)
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
        (rat_poly_mul_general_num_deg_Z n m n m)
        (rat_poly_mul_general_den_deg_Z n m n m) ”&&
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_add_center_dot"))
    (rat_poly_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_num_deg_Z n m n m))
    (rat_poly_general_den_deg_Z
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m))
    (rat_poly_add_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_dot"))
    (rat_poly_add_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m))
    (rat_poly_add_general_den_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_dot_x"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m)
    (rat_poly_mul_general_num_Z dir_x_num cx_num n n)
    (rat_poly_mul_general_den_Z dir_x_den cx_den m m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_dot_y"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m)
    (rat_poly_mul_general_num_Z dir_y_num cy_num n n)
    (rat_poly_mul_general_den_Z dir_y_den cy_den m m).


Definition hyperbola_missed_real_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z n m n m.

Definition hyperbola_missed_real_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z n m n m.

Definition hyperbola_missed_real_x_num_Z
  (real_num dir_x_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z real_num dir_x_num n n.

Definition hyperbola_missed_real_x_den_Z
  (real_den dir_x_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z real_den dir_x_den m m.

Definition hyperbola_missed_real_y_num_Z
  (real_num dir_y_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z real_num dir_y_num n n.

Definition hyperbola_missed_real_y_den_Z
  (real_den dir_y_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z real_den dir_y_den m m.

Definition hyperbola_missed_out_x_num_Z
  (center_x_num center_x_den real_num real_den
   dir_x_num dir_x_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    center_x_num center_x_den
    (hyperbola_missed_real_x_num_Z real_num dir_x_num n)
    (hyperbola_missed_real_x_den_Z real_den dir_x_den m)
    n m (hyperbola_missed_real_num_deg_Z n m)
    (hyperbola_missed_real_den_deg_Z n m).

Definition hyperbola_missed_out_x_den_Z
  (center_x_den real_den dir_x_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    center_x_den
    (hyperbola_missed_real_x_den_Z real_den dir_x_den m)
    m (hyperbola_missed_real_den_deg_Z n m).

Definition hyperbola_missed_out_y_num_Z
  (center_y_num center_y_den real_num real_den
   dir_y_num dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    center_y_num center_y_den
    (hyperbola_missed_real_y_num_Z real_num dir_y_num n)
    (hyperbola_missed_real_y_den_Z real_den dir_y_den m)
    n m (hyperbola_missed_real_num_deg_Z n m)
    (hyperbola_missed_real_den_deg_Z n m).

Definition hyperbola_missed_out_y_den_Z
  (center_y_den real_den dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    center_y_den
    (hyperbola_missed_real_y_den_Z real_den dir_y_den m)
    m (hyperbola_missed_real_den_deg_Z n m).

Definition rat_hyperbola_missed_point_call_ready_Z
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    real_num real_den dir_x_num dir_x_den n m n m /\
  rat_poly_mul_general_call_ready_Z
    real_num real_den dir_y_num dir_y_den n m n m /\
  rat_poly_sub_general_call_ready_Z
    center_x_num center_x_den
    (hyperbola_missed_real_x_num_Z real_num dir_x_num n)
    (hyperbola_missed_real_x_den_Z real_den dir_x_den m)
    n m (hyperbola_missed_real_num_deg_Z n m)
    (hyperbola_missed_real_den_deg_Z n m) /\
  rat_poly_sub_general_call_ready_Z
    center_y_num center_y_den
    (hyperbola_missed_real_y_num_Z real_num dir_y_num n)
    (hyperbola_missed_real_y_den_Z real_den dir_y_den m)
    n m (hyperbola_missed_real_num_deg_Z n m)
    (hyperbola_missed_real_den_deg_Z n m).

Definition rat_hyperbola_addsub_tmp_len_Z (an am bn bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_den_deg_Z am bm - 1.

Definition hyperbola_real2_num_Z (real_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z real_num real_num n n.

Definition hyperbola_real2_den_Z (real_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z real_den real_den m m.

Definition hyperbola_imag2_num_Z (imag_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z imag_num imag_num n n.

Definition hyperbola_imag2_den_Z (imag_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z imag_den imag_den m m.

Definition hyperbola_dir_norm_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_dir_norm_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_dir_norm_num_Z
  (dir_x_num dir_x_den dir_y_num dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    (rat_poly_mul_general_num_Z dir_x_num dir_x_num n n)
    (rat_poly_mul_general_den_Z dir_x_den dir_x_den m m)
    (rat_poly_mul_general_num_Z dir_y_num dir_y_num n n)
    (rat_poly_mul_general_den_Z dir_y_den dir_y_den m m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_dir_norm_den_Z
  (dir_x_den dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    (rat_poly_mul_general_den_Z dir_x_den dir_x_den m m)
    (rat_poly_mul_general_den_Z dir_y_den dir_y_den m m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_dir_norm2_num_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_num_deg_Z
    (hyperbola_dir_norm_num_deg_Z n m) (hyperbola_dir_norm_den_deg_Z n m).

Definition hyperbola_dir_norm2_den_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_den_deg_Z
    (hyperbola_dir_norm_num_deg_Z n m) (hyperbola_dir_norm_den_deg_Z n m).

Definition hyperbola_dir_norm2_num_Z
  (dir_x_num dir_x_den dir_y_num dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_dir_norm_num_Z dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_dir_norm_num_Z dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_dir_norm_num_deg_Z n m) (hyperbola_dir_norm_num_deg_Z n m).

Definition hyperbola_dir_norm2_den_Z
  (dir_x_den dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_dir_norm_den_Z dir_x_den dir_y_den n m)
    (hyperbola_dir_norm_den_Z dir_x_den dir_y_den n m)
    (hyperbola_dir_norm_den_deg_Z n m) (hyperbola_dir_norm_den_deg_Z n m).

Definition hyperbola_neg_center_dot2_num_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_num_deg_Z
    (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m).

Definition hyperbola_neg_center_dot2_den_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_den_deg_Z
    (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m).

Definition hyperbola_neg_center_dot2_num_Z
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_num_deg_Z n m).

Definition hyperbola_neg_center_dot2_den_Z
  (cx_den cy_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_center_dot_den_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m).

Definition hyperbola_center_cross2_num_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_num_deg_Z
    (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m).

Definition hyperbola_center_cross2_den_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_den_deg_Z
    (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m).

Definition hyperbola_center_cross2_num_Z
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_center_cross_num_Z
       cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_center_cross_num_Z
       cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_num_deg_Z n m).

Definition hyperbola_center_cross2_den_Z
  (cx_den cy_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (hyperbola_center_cross_den_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m).

Definition hyperbola_raw_f_left2_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (hyperbola_center_cross2_num_deg_Z n m)
    (hyperbola_center_cross2_den_deg_Z n m).

Definition hyperbola_raw_f_left2_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (hyperbola_center_cross2_num_deg_Z n m)
    (hyperbola_center_cross2_den_deg_Z n m).

Definition hyperbola_raw_f_scale_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_raw_f_scale_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_raw_f_left_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))) (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
    (hyperbola_raw_f_left2_num_deg_Z n m) (hyperbola_raw_f_left2_den_deg_Z n m).

Definition hyperbola_raw_f_left_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))) (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
    (hyperbola_raw_f_left2_num_deg_Z n m) (hyperbola_raw_f_left2_den_deg_Z n m).

Definition hyperbola_raw_f_tail_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (hyperbola_raw_f_scale_num_deg_Z n m) (hyperbola_raw_f_scale_den_deg_Z n m)
    (hyperbola_dir_norm2_num_deg_Z n m) (hyperbola_dir_norm2_den_deg_Z n m).

Definition hyperbola_raw_f_tail_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (hyperbola_raw_f_scale_num_deg_Z n m) (hyperbola_raw_f_scale_den_deg_Z n m)
    (hyperbola_dir_norm2_num_deg_Z n m) (hyperbola_dir_norm2_den_deg_Z n m).

Definition hyperbola_raw_f_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (hyperbola_raw_f_left_num_deg_Z n m) (hyperbola_raw_f_left_den_deg_Z n m)
    (hyperbola_raw_f_tail_num_deg_Z n m) (hyperbola_raw_f_tail_den_deg_Z n m).

Definition hyperbola_raw_f_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (hyperbola_raw_f_left_num_deg_Z n m) (hyperbola_raw_f_left_den_deg_Z n m)
    (hyperbola_raw_f_tail_num_deg_Z n m) (hyperbola_raw_f_tail_den_deg_Z n m).

Definition hyperbola_raw_f_left1_num_Z
  (cx_num cx_den cy_num cy_den imag_num
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    (hyperbola_neg_center_dot2_num_Z
       cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)).

Definition hyperbola_raw_f_left1_den_Z
  (cx_den cy_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (rat_poly_mul_general_den_Z imag_den imag_den m m)
    (hyperbola_neg_center_dot2_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)).

Definition hyperbola_raw_f_left2_num_Z
  (cx_num cx_den cy_num cy_den real_num
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_real2_num_Z real_num n)
    (hyperbola_center_cross2_num_Z
       cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (rat_poly_square_general_num_deg_Z n m)
    (hyperbola_center_cross2_num_deg_Z n m).

Definition hyperbola_raw_f_left2_den_Z
  (cx_den cy_den real_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_real2_den_Z real_den m)
    (hyperbola_center_cross2_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (rat_poly_square_general_den_deg_Z n m)
    (hyperbola_center_cross2_den_deg_Z n m).

Definition hyperbola_raw_f_left_num_Z
  (cx_num cx_den cy_num cy_den real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    (hyperbola_raw_f_left1_num_Z
       cx_num cx_den cy_num cy_den imag_num
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_raw_f_left1_den_Z cx_den cy_den imag_den dir_x_den dir_y_den n m)
    (hyperbola_raw_f_left2_num_Z
       cx_num cx_den cy_num cy_den real_num
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_raw_f_left2_den_Z cx_den cy_den real_den dir_x_den dir_y_den n m)
    (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))) (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
    (hyperbola_raw_f_left2_num_deg_Z n m) (hyperbola_raw_f_left2_den_deg_Z n m).

Definition hyperbola_raw_f_left_den_Z
  (cx_den cy_den real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    (hyperbola_raw_f_left1_den_Z cx_den cy_den imag_den dir_x_den dir_y_den n m)
    (hyperbola_raw_f_left2_den_Z cx_den cy_den real_den dir_x_den dir_y_den n m)
    (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))) (hyperbola_raw_f_left2_den_deg_Z n m).

Definition hyperbola_raw_f_scale_num_Z
  (real_num imag_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_real2_num_Z real_num n) (rat_poly_mul_general_num_Z imag_num imag_num n n)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m).

Definition hyperbola_raw_f_scale_den_Z
  (real_den imag_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_real2_den_Z real_den m) (rat_poly_mul_general_den_Z imag_den imag_den m m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition hyperbola_raw_f_tail_num_Z
  (real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (hyperbola_raw_f_scale_num_Z real_num imag_num n m)
    (hyperbola_dir_norm2_num_Z dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_raw_f_scale_num_deg_Z n m)
    (hyperbola_dir_norm2_num_deg_Z n m).

Definition hyperbola_raw_f_tail_den_Z
  (real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (hyperbola_raw_f_scale_den_Z real_den imag_den n m)
    (hyperbola_dir_norm2_den_Z dir_x_den dir_y_den n m)
    (hyperbola_raw_f_scale_den_deg_Z n m)
    (hyperbola_dir_norm2_den_deg_Z n m).

Definition rat_hyperbola_conic_raw_f_ready_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    (rat_poly_mul_general_den_Z imag_den imag_den m m)
    (hyperbola_neg_center_dot2_num_Z
       cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_neg_center_dot2_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))
    (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_real2_num_Z real_num n) (hyperbola_real2_den_Z real_den m)
    (rat_poly_mul_general_num_Z
       (hyperbola_center_cross_num_Z
          cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
       (hyperbola_center_cross_num_Z
          cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
       (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_num_deg_Z n m))
    (rat_poly_mul_general_den_Z
       (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
       (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
       (hyperbola_center_cross_den_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))
    (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)) /\
  rat_poly_add_general_call_ready_Z
    (rat_poly_mul_general_num_Z
       (rat_poly_mul_general_num_Z imag_num imag_num n n)
       (rat_poly_mul_general_num_Z
          (hyperbola_neg_center_dot_num_Z
             cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
          (hyperbola_neg_center_dot_num_Z
             cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
          (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_num_deg_Z n m))
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
    (rat_poly_mul_general_den_Z
       (rat_poly_mul_general_den_Z imag_den imag_den m m)
       (rat_poly_mul_general_den_Z
          (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
          (hyperbola_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
          (hyperbola_center_dot_den_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
    (rat_poly_mul_general_num_Z
       (hyperbola_real2_num_Z real_num n)
       (rat_poly_mul_general_num_Z
          (hyperbola_center_cross_num_Z
             cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
          (hyperbola_center_cross_num_Z
             cx_num cx_den cy_num cy_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
          (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_num_deg_Z n m))
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)))
    (rat_poly_mul_general_den_Z
       (hyperbola_real2_den_Z real_den m)
       (rat_poly_mul_general_den_Z
          (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
          (hyperbola_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
          (hyperbola_center_cross_den_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)))
    (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
    (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
    (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)))
    (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_real2_num_Z real_num n) (hyperbola_real2_den_Z real_den m)
    (rat_poly_mul_general_num_Z imag_num imag_num n n) (rat_poly_mul_general_den_Z imag_den imag_den m m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_raw_f_scale_num_Z real_num imag_num n m)
    (hyperbola_raw_f_scale_den_Z real_den imag_den n m)
    (hyperbola_dir_norm2_num_Z dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_dir_norm2_den_Z dir_x_den dir_y_den n m)
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (hyperbola_dir_norm2_num_deg_Z n m) (hyperbola_dir_norm2_den_deg_Z n m) /\
  rat_poly_sub_general_call_ready_Z
    (hyperbola_raw_f_left_num_Z
       cx_num cx_den cy_num cy_den real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_raw_f_left_den_Z cx_den cy_den real_den imag_den dir_x_den dir_y_den n m)
    (hyperbola_raw_f_tail_num_Z
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_raw_f_tail_den_Z real_den imag_den dir_x_den dir_y_den n m)
    (rat_poly_add_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))
          (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))
          (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))
          (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))
          (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))))
    (rat_poly_add_general_den_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))
          (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))
          (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))
          (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))
          (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (hyperbola_dir_norm2_num_deg_Z n m) (hyperbola_dir_norm2_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (hyperbola_dir_norm2_num_deg_Z n m) (hyperbola_dir_norm2_den_deg_Z n m)).

Definition rat_hyperbola_param_call_ready_Z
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
    (hyperbola_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_minus_t2_den_Z one_den t_den n m)
    (hyperbola_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_plus_t2_den_Z one_den t_den n m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m) /\
  rat_poly_div_general_call_ready_Z
    (hyperbola_two_t_num_Z two_num t_num n)
    (hyperbola_two_t_den_Z two_den t_den m)
    (hyperbola_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_plus_t2_den_Z one_den t_den n m)
    (hyperbola_two_t_num_deg_Z n)
    (hyperbola_two_t_den_deg_Z m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_alpha_num_Z one_num one_den t_num t_den n m)
    (hyperbola_alpha_den_Z one_den t_den one_num t_num n m)
    real_num real_den
    (hyperbola_alpha_num_deg_Z n m) (hyperbola_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_beta_num_Z two_num two_den t_num t_den one_num one_den n m)
    (hyperbola_beta_den_Z two_den t_den one_num one_den t_num n m)
    imag_num imag_den
    (hyperbola_beta_num_deg_Z n m) (hyperbola_beta_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    (hyperbola_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_x_num dir_x_den
    (hyperbola_real_alpha_num_deg_Z n m) (hyperbola_real_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    (hyperbola_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_y_num dir_y_den
    (hyperbola_imag_beta_num_deg_Z n m) (hyperbola_imag_beta_den_deg_Z n m) n m /\
  rat_poly_sub_general_call_ready_Z
    (hyperbola_real_coord_num_Z one_num one_den t_num t_den real_num dir_x_num n m)
    (hyperbola_real_coord_den_Z one_den t_den one_num t_num real_den dir_x_den n m)
    (hyperbola_imag_coord_num_Z two_num two_den t_num t_den one_num one_den imag_num dir_y_num n m)
    (hyperbola_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_y_den n m)
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) /\
  rat_poly_add_general_call_ready_Z
    center_x_num center_x_den
    (hyperbola_x_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_x_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    (hyperbola_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_y_num dir_y_den
    (hyperbola_real_alpha_num_deg_Z n m) (hyperbola_real_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    (hyperbola_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_x_num dir_x_den
    (hyperbola_imag_beta_num_deg_Z n m) (hyperbola_imag_beta_den_deg_Z n m) n m /\
  rat_poly_add_general_call_ready_Z
    (hyperbola_real_coord_num_Z one_num one_den t_num t_den real_num dir_y_num n m)
    (hyperbola_real_coord_den_Z one_den t_den one_num t_num real_den dir_y_den n m)
    (hyperbola_imag_coord_num_Z two_num two_den t_num t_den one_num one_den imag_num dir_x_num n m)
    (hyperbola_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_x_den n m)
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) /\
  rat_poly_add_general_call_ready_Z
    center_y_num center_y_den
    (hyperbola_y_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_y_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m).

Definition rat_hyperbola_param_after_t2_ready_Z
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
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
  rat_poly_mul_general_call_ready_Z
    two_num two_den t_num t_den n m n m /\
  rat_poly_div_general_call_ready_Z
    (hyperbola_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_minus_t2_den_Z one_den t_den n m)
    (hyperbola_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_plus_t2_den_Z one_den t_den n m)
    (hyperbola_one_minus_t2_num_deg_Z n m)
    (hyperbola_one_minus_t2_den_deg_Z n m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m) /\
  rat_poly_div_general_call_ready_Z
    (hyperbola_two_t_num_Z two_num t_num n)
    (hyperbola_two_t_den_Z two_den t_den m)
    (hyperbola_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_plus_t2_den_Z one_den t_den n m)
    (hyperbola_two_t_num_deg_Z n)
    (hyperbola_two_t_den_deg_Z m)
    (hyperbola_one_plus_t2_num_deg_Z n m)
    (hyperbola_one_plus_t2_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_alpha_num_Z one_num one_den t_num t_den n m)
    (hyperbola_alpha_den_Z one_den t_den one_num t_num n m)
    real_num real_den
    (hyperbola_alpha_num_deg_Z n m) (hyperbola_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_beta_num_Z two_num two_den t_num t_den one_num one_den n m)
    (hyperbola_beta_den_Z two_den t_den one_num one_den t_num n m)
    imag_num imag_den
    (hyperbola_beta_num_deg_Z n m) (hyperbola_beta_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    (hyperbola_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_x_num dir_x_den
    (hyperbola_real_alpha_num_deg_Z n m) (hyperbola_real_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    (hyperbola_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_y_num dir_y_den
    (hyperbola_imag_beta_num_deg_Z n m) (hyperbola_imag_beta_den_deg_Z n m) n m /\
  rat_poly_sub_general_call_ready_Z
    (hyperbola_real_coord_num_Z one_num one_den t_num t_den real_num dir_x_num n m)
    (hyperbola_real_coord_den_Z one_den t_den one_num t_num real_den dir_x_den n m)
    (hyperbola_imag_coord_num_Z two_num two_den t_num t_den one_num one_den imag_num dir_y_num n m)
    (hyperbola_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_y_den n m)
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) /\
  rat_poly_add_general_call_ready_Z
    center_x_num center_x_den
    (hyperbola_x_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_x_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    (hyperbola_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_y_num dir_y_den
    (hyperbola_real_alpha_num_deg_Z n m) (hyperbola_real_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (hyperbola_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    (hyperbola_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_x_num dir_x_den
    (hyperbola_imag_beta_num_deg_Z n m) (hyperbola_imag_beta_den_deg_Z n m) n m /\
  rat_poly_add_general_call_ready_Z
    (hyperbola_real_coord_num_Z one_num one_den t_num t_den real_num dir_y_num n m)
    (hyperbola_real_coord_den_Z one_den t_den one_num t_num real_den dir_y_den n m)
    (hyperbola_imag_coord_num_Z two_num two_den t_num t_den one_num one_den imag_num dir_x_num n m)
    (hyperbola_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_x_den n m)
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) /\
  rat_poly_add_general_call_ready_Z
    center_y_num center_y_den
    (hyperbola_y_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_y_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m).

Definition rat_hyperbola_param_workspace_undef_Z (ws : addr) (n m : Z) : Assertion :=
  rat_point_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "out"))
    (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m)
    (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "t2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_plus_t2"))
    (hyperbola_one_plus_t2_num_deg_Z n m) (hyperbola_one_plus_t2_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_minus_t2"))
    (hyperbola_one_minus_t2_num_deg_Z n m) (hyperbola_one_minus_t2_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "alpha"))
    (rat_poly_div_general_num_deg_Z
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_div_general_den_deg_Z
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "beta"))
    (rat_poly_div_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_div_general_den_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_alpha"))
    (hyperbola_real_alpha_num_deg_Z n m) (hyperbola_real_alpha_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_beta"))
    (hyperbola_imag_beta_num_deg_Z n m) (hyperbola_imag_beta_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_x"))
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_x"))
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_y"))
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_y"))
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "x_shift"))
    (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "y_shift"))
    (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_t2"))
    n m **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_plus_t2"))
    (rat_poly_general_num_deg_Z n (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (rat_poly_square_general_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z n m
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_minus_t2"))
    (rat_poly_general_num_deg_Z n (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (rat_poly_square_general_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z n m
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_alpha"))
    (rat_poly_general_num_deg_Z
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_general_den_deg_Z
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_beta"))
    (rat_poly_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_general_den_deg_Z
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_alpha"))
    (rat_poly_general_num_deg_Z (hyperbola_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_beta"))
    (rat_poly_general_num_deg_Z (hyperbola_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_x"))
    (rat_poly_general_num_deg_Z (hyperbola_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_x"))
    (rat_poly_general_num_deg_Z (hyperbola_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift"))
    (rat_poly_general_num_deg_Z (hyperbola_real_coord_num_deg_Z n m) (hyperbola_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (hyperbola_real_coord_den_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_x"))
    (rat_poly_general_num_deg_Z n (hyperbola_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (hyperbola_shift_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_y"))
    (rat_poly_general_num_deg_Z (hyperbola_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_y"))
    (rat_poly_general_num_deg_Z (hyperbola_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift"))
    (rat_poly_general_num_deg_Z (hyperbola_real_coord_num_deg_Z n m) (hyperbola_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (hyperbola_real_coord_den_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (hyperbola_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (hyperbola_shift_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m)).

Definition rat_hyperbola_param_after_t2_workspace_Z
  (ws : addr) (t_num t_den : list Z) (n m : Z) : Assertion :=
  rat_point_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "out"))
    (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m)
    (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "t2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (hyperbola_t2_num_Z t_num n)
    (hyperbola_t2_den_Z t_den m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_plus_t2"))
    (rat_poly_sub_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_sub_general_den_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_minus_t2"))
    (rat_poly_add_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "alpha"))
    (rat_poly_div_general_num_deg_Z
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_div_general_den_deg_Z
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "beta"))
    (rat_poly_div_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_div_general_den_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_alpha"))
    (hyperbola_real_alpha_num_deg_Z n m) (hyperbola_real_alpha_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_beta"))
    (hyperbola_imag_beta_num_deg_Z n m) (hyperbola_imag_beta_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_x"))
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_x"))
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_y"))
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_y"))
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "x_shift"))
    (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "y_shift"))
    (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_t2")) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_plus_t2"))
    (rat_poly_general_num_deg_Z n (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_sub_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_minus_t2"))
    (rat_poly_general_num_deg_Z n (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_alpha"))
    (rat_poly_general_num_deg_Z (hyperbola_one_minus_t2_num_deg_Z n m) (hyperbola_one_plus_t2_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (hyperbola_one_minus_t2_den_deg_Z n m) (hyperbola_one_plus_t2_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_beta"))
    (rat_poly_general_num_deg_Z (hyperbola_two_t_num_deg_Z n) (hyperbola_one_plus_t2_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (hyperbola_two_t_den_deg_Z m) (hyperbola_one_plus_t2_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_alpha"))
    (rat_poly_general_num_deg_Z (hyperbola_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_beta"))
    (rat_poly_general_num_deg_Z (hyperbola_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_x"))
    (rat_poly_general_num_deg_Z (hyperbola_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_x"))
    (rat_poly_general_num_deg_Z (hyperbola_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift"))
    (rat_poly_general_num_deg_Z (hyperbola_real_coord_num_deg_Z n m) (hyperbola_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (hyperbola_real_coord_den_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_x"))
    (rat_poly_general_num_deg_Z n (hyperbola_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (hyperbola_shift_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_y"))
    (rat_poly_general_num_deg_Z (hyperbola_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_y"))
    (rat_poly_general_num_deg_Z (hyperbola_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift"))
    (rat_poly_general_num_deg_Z (hyperbola_real_coord_num_deg_Z n m) (hyperbola_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (hyperbola_real_coord_den_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (hyperbola_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (hyperbola_shift_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m)).

Definition rat_hyperbola_param_workspace_result_Z
  (ws : addr)
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
    rat_poly_store_value_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "out" .ₛ "x"))
      (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m)
      (hyperbola_out_x_num_Z
         center_x_num center_x_den
         one_num one_den two_num two_den t_num t_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den n m)
      (hyperbola_out_x_den_Z
         center_x_den one_den two_den t_den one_num t_num
         real_den imag_den dir_x_den dir_y_den n m) **
    rat_poly_store_value_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "out" .ₛ "y"))
      (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m)
      (hyperbola_out_y_num_Z
         center_y_num center_y_den
         one_num one_den two_num two_den t_num t_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den n m)
      (hyperbola_out_y_den_Z
         center_y_den one_den two_den t_den one_num t_num
         real_den imag_den dir_x_den dir_y_den n m) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "t2")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_plus_t2")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_minus_t2")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "two_t")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "alpha")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "beta")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_alpha")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_beta")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_x")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_x")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_y")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_y")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "x_shift")) **
    rat_poly_store_exists_Z (&(ws # "rat_hyperbola_param_workspace" ->ₛ "y_shift")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_t2")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_plus_t2")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_minus_t2")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_two_t")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_alpha")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_beta")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_alpha")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_beta")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_x")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_x")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_x")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_y")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_y")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_y")).

Definition rat_hyperbola_param_call_frame_Z
  (ws e t one two : addr)
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "x"))
    n m center_x_num center_x_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "y"))
    n m center_y_num center_y_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_hyperbola" ->ₛ "real_scale"))
    n m real_num real_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_hyperbola" ->ₛ "imag_scale"))
    n m imag_num imag_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_hyperbola" ->ₛ "dir_x"))
    n m dir_x_num dir_x_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_hyperbola" ->ₛ "dir_y"))
    n m dir_y_num dir_y_den **
  rat_poly_store_value_exists_Z t n m t_num t_den **
  rat_poly_store_value_exists_Z one n m one_num one_den **
  rat_poly_store_value_exists_Z two n m two_num two_den **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "two_t"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_two_t"))
    (rat_poly_general_num_deg_Z n n)
    (rat_poly_general_den_deg_Z m m) **
  rat_hyperbola_param_workspace_undef_Z ws n m.

Definition rat_hyperbola_param_after_addsub_workspace_Z
  (ws : addr) (one_num one_den t_num t_den : list Z) (n m : Z) : Assertion :=
  rat_point_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "out"))
    (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m)
    (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "t2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (hyperbola_t2_num_Z t_num n)
    (hyperbola_t2_den_Z t_den m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_plus_t2"))
    (rat_poly_sub_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_sub_general_den_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (hyperbola_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_plus_t2_den_Z one_den t_den n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "one_minus_t2"))
    (rat_poly_add_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (hyperbola_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (hyperbola_one_minus_t2_den_Z one_den t_den n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "alpha"))
    (hyperbola_alpha_num_deg_Z n m) (hyperbola_alpha_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "beta"))
    (hyperbola_beta_num_deg_Z n m) (hyperbola_beta_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_alpha"))
    (hyperbola_real_alpha_num_deg_Z n m) (hyperbola_real_alpha_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_beta"))
    (hyperbola_imag_beta_num_deg_Z n m) (hyperbola_imag_beta_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_x"))
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_x"))
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_y"))
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_y"))
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "x_shift"))
    (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "y_shift"))
    (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_t2")) **
  rat_poly_binary_workspace_tmp_store_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_plus_t2")) **
  rat_poly_binary_workspace_tmp_store_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_minus_t2")) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_alpha"))
    (rat_poly_general_num_deg_Z
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_general_den_deg_Z
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_beta"))
    (rat_poly_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_general_den_deg_Z
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_alpha"))
    (rat_poly_general_num_deg_Z (hyperbola_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_beta"))
    (rat_poly_general_num_deg_Z (hyperbola_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_x"))
    (rat_poly_general_num_deg_Z (hyperbola_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_x"))
    (rat_poly_general_num_deg_Z (hyperbola_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift"))
    (rat_poly_general_num_deg_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_x"))
    (rat_poly_general_num_deg_Z n (hyperbola_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (hyperbola_shift_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_y"))
    (rat_poly_general_num_deg_Z (hyperbola_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_y"))
    (rat_poly_general_num_deg_Z (hyperbola_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift"))
    (rat_poly_general_num_deg_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (hyperbola_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (hyperbola_shift_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m)).

Definition rat_hyperbola_param_result_frame_Z
  (ws e t one two : addr)
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
    “rat_hyperbola_param_point_spec_R
        (hyperbola_out_x_num_Z
           center_x_num center_x_den
           one_num one_den two_num two_den t_num t_den
           real_num real_den imag_num imag_den
           dir_x_num dir_x_den dir_y_num dir_y_den n m)
        (hyperbola_out_x_den_Z
           center_x_den one_den two_den t_den one_num t_num
           real_den imag_den dir_x_den dir_y_den n m)
        (hyperbola_out_y_num_Z
           center_y_num center_y_den
           one_num one_den two_num two_den t_num t_den
           real_num real_den imag_num imag_den
           dir_x_num dir_x_den dir_y_num dir_y_den n m)
        (hyperbola_out_y_den_Z
           center_y_den one_den two_den t_den one_num t_num
           real_den imag_den dir_x_den dir_y_den n m)
        center_x_num center_x_den center_y_num center_y_den
        one_num one_den two_num two_den t_num t_den
        real_num real_den imag_num imag_den
        dir_x_num dir_x_den dir_y_num dir_y_den n m ”&&
    rat_hyperbola_param_workspace_result_Z
      ws
      center_x_num center_x_den center_y_num center_y_den
      one_num one_den two_num two_den t_num t_den
      real_num real_den imag_num imag_den
      dir_x_num dir_x_den dir_y_num dir_y_den
      n m **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "x"))
      n m center_x_num center_x_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "y"))
      n m center_y_num center_y_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "real_scale"))
      n m real_num real_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "imag_scale"))
      n m imag_num imag_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "dir_x"))
      n m dir_x_num dir_x_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "dir_y"))
      n m dir_y_num dir_y_den **
    rat_poly_store_value_exists_Z one n m one_num one_den **
    rat_poly_store_value_exists_Z two n m two_num two_den **
    rat_poly_store_value_exists_Z t n m t_num t_den.

Definition rat_hyperbola_missed_point_result_frame_Z
  (ws e zero : addr)
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   zero_num zero_den : list Z)
  (n m : Z) : Assertion :=
    “rat_hyperbola_missed_point_spec_R
        center_x_num center_x_den center_y_num center_y_den
        real_num real_den
        dir_x_num dir_x_den dir_y_num dir_y_den
        (hyperbola_missed_out_x_num_Z
           center_x_num center_x_den real_num real_den
           dir_x_num dir_x_den n m)
        (hyperbola_missed_out_x_den_Z
           center_x_den real_den dir_x_den n m)
        (hyperbola_missed_out_y_num_Z
           center_y_num center_y_den real_num real_den
           dir_y_num dir_y_den n m)
        (hyperbola_missed_out_y_den_Z
           center_y_den real_den dir_y_den n m) ”&&
    rat_poly_store_value_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "out" .ₛ "x"))
      (rat_poly_sub_general_num_deg_Z
         n m
         (rat_poly_mul_general_num_deg_Z n m n m)
         (rat_poly_mul_general_den_deg_Z n m n m))
      (rat_poly_sub_general_den_deg_Z
         n m
         (rat_poly_mul_general_num_deg_Z n m n m)
         (rat_poly_mul_general_den_deg_Z n m n m))
      (rat_poly_sub_general_num_Z
         center_x_num center_x_den
         (rat_poly_mul_general_num_Z real_num dir_x_num n n)
         (rat_poly_mul_general_den_Z real_den dir_x_den m m)
         n m
         (rat_poly_mul_general_num_deg_Z n m n m)
         (rat_poly_mul_general_den_deg_Z n m n m))
      (rat_poly_sub_general_den_Z
         center_x_den
         (rat_poly_mul_general_den_Z real_den dir_x_den m m)
         m
         (rat_poly_mul_general_den_deg_Z n m n m)) **
    rat_poly_store_value_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "out" .ₛ "y"))
      (rat_poly_sub_general_num_deg_Z
         n m
         (rat_poly_mul_general_num_deg_Z n m n m)
         (rat_poly_mul_general_den_deg_Z n m n m))
      (rat_poly_sub_general_den_deg_Z
         n m
         (rat_poly_mul_general_num_deg_Z n m n m)
         (rat_poly_mul_general_den_deg_Z n m n m))
      (rat_poly_sub_general_num_Z
         center_y_num center_y_den
         (rat_poly_mul_general_num_Z real_num dir_y_num n n)
         (rat_poly_mul_general_den_Z real_den dir_y_den m m)
         n m
         (rat_poly_mul_general_num_deg_Z n m n m)
         (rat_poly_mul_general_den_deg_Z n m n m))
      (rat_poly_sub_general_den_Z
         center_y_den
         (rat_poly_mul_general_den_Z real_den dir_y_den m m)
         m
         (rat_poly_mul_general_den_deg_Z n m n m)) **
    rat_poly_store_value_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "real_x"))
      (rat_poly_mul_general_num_deg_Z n m n m)
      (rat_poly_mul_general_den_deg_Z n m n m)
      (rat_poly_mul_general_num_Z real_num dir_x_num n n)
      (rat_poly_mul_general_den_Z real_den dir_x_den m m) **
    rat_poly_store_value_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "real_y"))
      (rat_poly_mul_general_num_deg_Z n m n m)
      (rat_poly_mul_general_den_deg_Z n m n m)
      (rat_poly_mul_general_num_Z real_num dir_y_num n n)
      (rat_poly_mul_general_den_Z real_den dir_y_den m m) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "op_real_x")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "op_real_y")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "op_out_x")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ "op_out_y")) **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "x"))
      n m center_x_num center_x_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "center" .ₛ "y"))
      n m center_y_num center_y_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "real_scale"))
      n m real_num real_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "imag_scale"))
      n m imag_num imag_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "dir_x"))
      n m dir_x_num dir_x_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_hyperbola" ->ₛ "dir_y"))
      n m dir_y_num dir_y_den **
    rat_poly_store_value_exists_Z zero n m zero_num zero_den.

Definition rat_hyperbola_param_after_mul_two_t_tail_Z
  (ws : addr) (n m : Z) : Assertion :=
  rat_point_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "out"))
    (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m)
    (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_y"))
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_y"))
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "x_shift"))
    (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "y_shift"))
    (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_t2")) **
  rat_poly_binary_workspace_tmp_store_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_plus_t2")) **
  rat_poly_binary_workspace_tmp_store_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_one_minus_t2")) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_two_t")) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_x_shift"))
    (rat_poly_general_num_deg_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_x"))
    (rat_poly_general_num_deg_Z n (hyperbola_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (hyperbola_shift_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_y"))
    (rat_poly_general_num_deg_Z (hyperbola_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_y"))
    (rat_poly_general_num_deg_Z (hyperbola_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift"))
    (rat_poly_general_num_deg_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (hyperbola_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (hyperbola_shift_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m)).

Definition rat_hyperbola_param_y_tail_Z
  (ws : addr) (n m : Z) : Assertion :=
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "out" .ₛ "y"))
    (hyperbola_out_num_deg_Z n m) (hyperbola_out_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "real_y"))
    (hyperbola_real_coord_num_deg_Z n m) (hyperbola_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "imag_y"))
    (hyperbola_imag_coord_num_deg_Z n m) (hyperbola_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "y_shift"))
    (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_real_y"))
    (rat_poly_general_num_deg_Z (hyperbola_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_imag_y"))
    (rat_poly_general_num_deg_Z (hyperbola_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_y_shift"))
    (rat_poly_general_num_deg_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       (hyperbola_real_coord_num_deg_Z n m)
       (hyperbola_real_coord_den_deg_Z n m)
       (hyperbola_imag_coord_num_deg_Z n m)
       (hyperbola_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (hyperbola_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (hyperbola_shift_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       n m (hyperbola_shift_num_deg_Z n m) (hyperbola_shift_den_deg_Z n m)).

Definition rat_hyperbola_conic_raw_f_rest_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "real2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (hyperbola_real2_num_Z real_num n) (hyperbola_real2_den_Z real_den m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "dir_norm2"))
    (hyperbola_dir_norm2_num_deg_Z n m) (hyperbola_dir_norm2_den_deg_Z n m)
    (hyperbola_dir_norm2_num_Z dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (hyperbola_dir_norm2_den_Z dir_x_den dir_y_den n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_real_imag"))
    (rat_poly_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (hyperbola_center_cross2_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (rat_poly_square_general_den_deg_Z n m)
       (hyperbola_center_cross2_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_f_left2"))
    (hyperbola_raw_f_left2_num_deg_Z n m) (hyperbola_raw_f_left2_den_deg_Z n m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_add_raw_f_left"))
    (rat_poly_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
       (hyperbola_raw_f_left2_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
       (hyperbola_raw_f_left2_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
       (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)))
       (hyperbola_raw_f_left2_num_deg_Z n m)
       (hyperbola_raw_f_left2_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_f_left"))
    (rat_poly_add_general_num_deg_Z (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))) (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))) (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))) (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)))) (rat_poly_add_general_den_deg_Z (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))) (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_dot_num_deg_Z n m) (hyperbola_center_dot_den_deg_Z n m))) (rat_poly_mul_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m))) (rat_poly_mul_general_den_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_num_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)) (rat_poly_square_general_den_deg_Z (hyperbola_center_cross_num_deg_Z n m) (hyperbola_center_cross_den_deg_Z n m)))) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_f_scale"))
    (hyperbola_raw_f_scale_num_deg_Z n m) (hyperbola_raw_f_scale_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_norm_tail"))
    (rat_poly_general_num_deg_Z
       (hyperbola_raw_f_scale_num_deg_Z n m)
       (hyperbola_dir_norm2_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_raw_f_scale_den_deg_Z n m)
       (hyperbola_dir_norm2_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw_f_tail"))
    (hyperbola_raw_f_tail_num_deg_Z n m) (hyperbola_raw_f_tail_den_deg_Z n m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_raw_f"))
    (rat_poly_general_num_deg_Z
       (hyperbola_raw_f_left_num_deg_Z n m)
       (hyperbola_raw_f_tail_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (hyperbola_raw_f_left_den_deg_Z n m)
       (hyperbola_raw_f_tail_den_deg_Z n m))
    (rat_hyperbola_addsub_tmp_len_Z
       (hyperbola_raw_f_left_num_deg_Z n m)
       (hyperbola_raw_f_left_den_deg_Z n m)
       (hyperbola_raw_f_tail_num_deg_Z n m)
       (hyperbola_raw_f_tail_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "F"))
    (hyperbola_raw_f_num_deg_Z n m) (hyperbola_raw_f_den_deg_Z n m).

Definition rat_hyperbola_conic_raw_f_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "imag2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    (rat_poly_mul_general_den_Z imag_den imag_den m m) **
  rat_hyperbola_conic_raw_f_square_dot_resources_Z
    ws
    cx_num cx_den cy_num cy_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    n m **
  rat_hyperbola_conic_raw_f_square_cross_resources_Z
    ws
    cx_num cx_den cy_num cy_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    n m **
  rat_hyperbola_conic_raw_f_rest_resources_Z
    ws
    cx_num cx_den cy_num cy_den
    real_num real_den imag_num imag_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    n m.

Definition rat_hyperbola_conic_raw_call_frame_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   two_num two_den : list Z)
  (n m : Z) : Assertion :=
  emp.

Definition rat_hyperbola_conic_raw_result_frame_Z
  (ws : addr)
  (raw_a_num_deg raw_a_den_deg raw_b_num_deg raw_b_den_deg
   raw_c_num_deg raw_c_den_deg raw_d_num_deg raw_d_den_deg
   raw_e_num_deg raw_e_den_deg raw_f_num_deg raw_f_den_deg : Z)
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   two_num two_den : list Z)
  (n m : Z) : Assertion :=
  EX raw_a_num : list Z, EX raw_a_den : list Z,
  EX raw_b_num : list Z, EX raw_b_den : list Z,
  EX raw_c_num : list Z, EX raw_c_den : list Z,
  EX raw_d_num : list Z, EX raw_d_den : list Z,
  EX raw_e_num : list Z, EX raw_e_den : list Z,
  EX raw_f_num : list Z, EX raw_f_den : list Z,
    “rat_hyperbola_conic_raw_spec_R
        cx_num cx_den cy_num cy_den
        real_num real_den imag_num imag_den
        dir_x_num dir_x_den dir_y_num dir_y_den
        raw_a_num raw_a_den raw_b_num raw_b_den
        raw_c_num raw_c_den raw_d_num raw_d_den
        raw_e_num raw_e_den raw_f_num raw_f_den ”    && rat_poly_store_value_exists_Z
         (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "A"))
         raw_a_num_deg raw_a_den_deg raw_a_num raw_a_den **
       rat_poly_store_value_exists_Z
         (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "B"))
         raw_b_num_deg raw_b_den_deg raw_b_num raw_b_den **
       rat_poly_store_value_exists_Z
         (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "C"))
         raw_c_num_deg raw_c_den_deg raw_c_num raw_c_den **
       rat_poly_store_value_exists_Z
         (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "D"))
         raw_d_num_deg raw_d_den_deg raw_d_num raw_d_den **
       rat_poly_store_value_exists_Z
         (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "E"))
         raw_e_num_deg raw_e_den_deg raw_e_num raw_e_den **
       rat_poly_store_value_exists_Z
         (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "F"))
         raw_f_num_deg raw_f_den_deg raw_f_num raw_f_den.

Definition rat_hyperbola_conic_raw_pre_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   two_num two_den : list Z)
  (n m : Z) : Assertion :=
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "A"))
    (hyperbola_raw_a_num_deg_Z n m) (hyperbola_raw_a_den_deg_Z n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "raw" .ₛ "B"))
    (hyperbola_raw_b_num_deg_Z n m) (hyperbola_raw_b_den_deg_Z n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "real2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "imag2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "dir_x2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "dir_y2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "dir_xy"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "dir_norm"))
    (rat_poly_add_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "dir_norm2"))
    (rat_poly_square_general_num_deg_Z
       (rat_poly_add_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_square_general_den_deg_Z
       (rat_poly_add_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_dot_x"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_dot_y"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_dot"))
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "neg_center_dot"))
    (hyperbola_center_dot_num_deg_Z n m)
    (hyperbola_center_dot_den_deg_Z n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_cross_x"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_cross_y"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "center_cross"))
    (hyperbola_center_cross_num_deg_Z n m)
    (hyperbola_center_cross_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_square_real")) n m **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_square_imag")) n m **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_square_dir_x")) n m **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_square_dir_y")) n m **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_dir_xy"))
    (rat_poly_general_num_deg_Z n n)
    (rat_poly_general_den_deg_Z m m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_add_dir_norm"))
    (rat_poly_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_square_dir_norm"))
    (rat_poly_add_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_center_dot_x"))
    (rat_poly_general_num_deg_Z n n)
    (rat_poly_general_den_deg_Z m m) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_center_dot_y"))
    (rat_poly_general_num_deg_Z n n)
    (rat_poly_general_den_deg_Z m m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_add_center_dot"))
    (rat_poly_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_num_deg_Z n m n m))
    (rat_poly_general_den_deg_Z
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m))
    (rat_poly_add_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_center_cross_x"))
    (rat_poly_general_num_deg_Z n n)
    (rat_poly_general_den_deg_Z m m) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_center_cross_y"))
    (rat_poly_general_num_deg_Z n n)
    (rat_poly_general_den_deg_Z m m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_sub_center_cross"))
    (rat_poly_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_num_deg_Z n m n m))
    (rat_poly_general_den_deg_Z
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m))
    (rat_poly_sub_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)
       (rat_poly_mul_general_num_deg_Z n m n m)
       (rat_poly_mul_general_den_deg_Z n m n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_raw_a1"))
    (rat_poly_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_raw_a2"))
    (rat_poly_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_add_raw_a"))
    (rat_poly_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_general_den_deg_Z
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_add_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_binary_workspace_tmp_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_sub_raw_b_base"))
    (rat_poly_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (rat_poly_square_general_den_deg_Z n m) (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_sub_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m) (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_raw_b_base"))
    (rat_poly_general_num_deg_Z (hyperbola_raw_b_base_num_deg_Z n m) (hyperbola_dir_xy_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (hyperbola_raw_b_base_den_deg_Z n m) (hyperbola_dir_xy_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_mul_raw_b_two"))
    (rat_poly_general_num_deg_Z (hyperbola_raw_b_scaled_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (hyperbola_raw_b_scaled_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "op_linear_center"))
    (rat_poly_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m) n m)
       (hyperbola_center_dot_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m) n m)
       (hyperbola_center_dot_den_deg_Z n m)) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "tmp2"))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m) n m)
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m) n m)
       (hyperbola_center_dot_num_deg_Z n m)
       (hyperbola_center_dot_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m) n m)
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m) n m)
       (hyperbola_center_dot_num_deg_Z n m)
       (hyperbola_center_dot_den_deg_Z n m)) **
  rat_poly_undef_exists_Z (&(ws # "rat_hyperbola_conic_workspace" ->ₛ "tmp3"))
    (rat_poly_sub_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_sub_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_hyperbola_conic_raw_d_resources_Z
    ws cx_num cx_den cy_num cy_den
    real_num real_den imag_num imag_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    two_num two_den n m **
  rat_hyperbola_conic_raw_f_resources_Z
    ws cx_num cx_den cy_num cy_den
    real_num real_den imag_num imag_den
    dir_x_num dir_x_den dir_y_num dir_y_den n m **
  rat_hyperbola_conic_raw_e_tail_ready_resources_Z
    ws cx_num cx_den cy_num cy_den
    real_num real_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    two_num two_den n m **
  rat_hyperbola_conic_raw_call_frame_Z
    ws cx_num cx_den cy_num cy_den
    real_num real_den imag_num imag_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    two_num two_den n m.


