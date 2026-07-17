Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Reals.Reals.
From SimpleC.SL Require Import CommonAssertion Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_model.
From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_extra_lib.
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

Definition rat_ellipse_store_Z
  (e cx_num_ptr cx_den_ptr cy_num_ptr cy_den_ptr
     real_num_ptr real_den_ptr imag_num_ptr imag_den_ptr
     dir_x_num_ptr dir_x_den_ptr dir_y_num_ptr dir_y_den_ptr : addr)
  (n m : Z)
  (cx_num cx_den cy_num cy_den
     real_num real_den imag_num imag_den
     dir_x_num dir_x_den dir_y_num dir_y_den : list Z) : Assertion :=
  rat_point_store_Z
    (&(e # "rat_ellipse" ->ₛ"center"))
    cx_num_ptr cx_den_ptr cy_num_ptr cy_den_ptr
    n m n m cx_num cx_den cy_num cy_den **
  rat_poly_store_Z
    (&(e # "rat_ellipse" ->ₛ"real_scale"))
    real_num_ptr real_den_ptr n m real_num real_den **
  rat_poly_store_Z
    (&(e # "rat_ellipse" ->ₛ"imag_scale"))
    imag_num_ptr imag_den_ptr n m imag_num imag_den **
  rat_poly_store_Z
    (&(e # "rat_ellipse" ->ₛ"dir_x"))
    dir_x_num_ptr dir_x_den_ptr n m dir_x_num dir_x_den **
  rat_poly_store_Z
    (&(e # "rat_ellipse" ->ₛ"dir_y"))
    dir_y_num_ptr dir_y_den_ptr n m dir_y_num dir_y_den.

Definition rp_add_num_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_den_deg_Z am bm - 1.

Definition rp_add_den_deg_Z (_an am _bn bm : Z) : Z :=
  rat_poly_general_den_deg_Z am bm + rat_poly_general_den_deg_Z am bm - 1.

Definition rp_mul_num_deg_Z (an _am bn _bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_num_deg_Z an bn - 1.

Definition rp_mul_den_deg_Z (_an am _bn bm : Z) : Z :=
  rat_poly_general_den_deg_Z am bm + rat_poly_general_den_deg_Z am bm - 1.

Definition rp_div_num_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_den_deg_Z am bm - 1.

Definition rp_div_den_deg_Z (an am bn bm : Z) : Z :=
  rat_poly_general_den_deg_Z am bm + rat_poly_general_num_deg_Z an bn - 1.

Definition ellipse_t2_num_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_num_deg_Z n m.

Definition ellipse_t2_den_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_den_deg_Z n m.

Definition ellipse_t2_num_Z (t_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z t_num t_num n n.

Definition ellipse_t2_den_Z (t_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z t_den t_den m m.

Definition ellipse_one_plus_t2_num_deg_Z (n m : Z) : Z :=
  rp_add_num_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_one_plus_t2_den_deg_Z (n m : Z) : Z :=
  rp_add_den_deg_Z n m
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_one_plus_t2_num_Z
  (one_num one_den t_num t_den : list Z) (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    one_num one_den
    (ellipse_t2_num_Z t_num n) (ellipse_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_one_plus_t2_den_Z
  (one_den t_den : list Z) (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    one_den (ellipse_t2_den_Z t_den m)
    m (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_one_minus_t2_num_Z
  (one_num one_den t_num t_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    one_num one_den
    (ellipse_t2_num_Z t_num n) (ellipse_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_one_minus_t2_den_Z
  (one_den t_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    one_den (ellipse_t2_den_Z t_den m)
    m (rat_poly_square_general_den_deg_Z n m).

Definition ellipse_two_t_num_deg_Z (n : Z) : Z := rp_mul_num_deg_Z n 0 n 0.
Definition ellipse_two_t_den_deg_Z (m : Z) : Z := rp_mul_den_deg_Z 0 m 0 m.

Definition ellipse_two_t_num_Z (two_num t_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z two_num t_num n n.

Definition ellipse_two_t_den_Z (two_den t_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z two_den t_den m m.

Definition ellipse_alpha_num_deg_Z (n m : Z) : Z :=
  rp_div_num_deg_Z
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m).

Definition ellipse_alpha_den_deg_Z (n m : Z) : Z :=
  rp_div_den_deg_Z
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m).

Definition ellipse_alpha_num_Z
  (one_num one_den t_num t_den : list Z) (n m : Z) : list Z :=
  rat_poly_div_general_num_Z
    (ellipse_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_plus_t2_den_Z one_den t_den n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m).

Definition ellipse_alpha_den_Z
  (one_den t_den one_num t_num : list Z) (n m : Z) : list Z :=
  rat_poly_div_general_den_Z
    (ellipse_one_minus_t2_den_Z one_den t_den n m)
    (ellipse_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m).

Definition ellipse_beta_num_Z
  (two_num two_den t_num t_den one_num one_den : list Z) (n m : Z) : list Z :=
  rat_poly_div_general_num_Z
    (ellipse_two_t_num_Z two_num t_num n)
    (ellipse_one_plus_t2_den_Z one_den t_den n m)
    (ellipse_two_t_num_deg_Z n)
    (ellipse_two_t_den_deg_Z m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m).

Definition ellipse_beta_den_Z
  (two_den t_den one_num one_den t_num : list Z) (n m : Z) : list Z :=
  rat_poly_div_general_den_Z
    (ellipse_two_t_den_Z two_den t_den m)
    (ellipse_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_two_t_num_deg_Z n)
    (ellipse_two_t_den_deg_Z m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m).

Definition ellipse_beta_num_deg_Z (n m : Z) : Z :=
  rp_div_num_deg_Z
    (ellipse_two_t_num_deg_Z n)
    (ellipse_two_t_den_deg_Z m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m).

Definition ellipse_beta_den_deg_Z (n m : Z) : Z :=
  rp_div_den_deg_Z
    (ellipse_two_t_num_deg_Z n)
    (ellipse_two_t_den_deg_Z m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m).

Definition ellipse_real_alpha_num_deg_Z (n m : Z) : Z :=
  rp_mul_num_deg_Z (ellipse_alpha_num_deg_Z n m) (ellipse_alpha_den_deg_Z n m) n m.

Definition ellipse_real_alpha_den_deg_Z (n m : Z) : Z :=
  rp_mul_den_deg_Z (ellipse_alpha_num_deg_Z n m) (ellipse_alpha_den_deg_Z n m) n m.

Definition ellipse_imag_beta_num_deg_Z (n m : Z) : Z :=
  rp_mul_num_deg_Z (ellipse_beta_num_deg_Z n m) (ellipse_beta_den_deg_Z n m) n m.

Definition ellipse_imag_beta_den_deg_Z (n m : Z) : Z :=
  rp_mul_den_deg_Z (ellipse_beta_num_deg_Z n m) (ellipse_beta_den_deg_Z n m) n m.

Definition ellipse_real_alpha_num_Z
  (one_num one_den t_num t_den real_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_alpha_num_Z one_num one_den t_num t_den n m)
    real_num
    (ellipse_alpha_num_deg_Z n m) n.

Definition ellipse_real_alpha_den_Z
  (one_den t_den one_num t_num real_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_alpha_den_Z one_den t_den one_num t_num n m)
    real_den
    (ellipse_alpha_den_deg_Z n m) m.

Definition ellipse_imag_beta_num_Z
  (two_num two_den t_num t_den one_num one_den imag_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_beta_num_Z two_num two_den t_num t_den one_num one_den n m)
    imag_num
    (ellipse_beta_num_deg_Z n m) n.

Definition ellipse_imag_beta_den_Z
  (two_den t_den one_num one_den t_num imag_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_beta_den_Z two_den t_den one_num one_den t_num n m)
    imag_den
    (ellipse_beta_den_deg_Z n m) m.

Definition ellipse_real_coord_num_deg_Z (n m : Z) : Z :=
  rp_mul_num_deg_Z (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m.

Definition ellipse_real_coord_den_deg_Z (n m : Z) : Z :=
  rp_mul_den_deg_Z (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m.

Definition ellipse_imag_coord_num_deg_Z (n m : Z) : Z :=
  rp_mul_num_deg_Z (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m.

Definition ellipse_imag_coord_den_deg_Z (n m : Z) : Z :=
  rp_mul_den_deg_Z (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m.

Definition ellipse_real_coord_num_Z
  (one_num one_den t_num t_den real_num dir_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    dir_num
    (ellipse_real_alpha_num_deg_Z n m) n.

Definition ellipse_real_coord_den_Z
  (one_den t_den one_num t_num real_den dir_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_den
    (ellipse_real_alpha_den_deg_Z n m) m.

Definition ellipse_imag_coord_num_Z
  (two_num two_den t_num t_den one_num one_den imag_num dir_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    dir_num
    (ellipse_imag_beta_num_deg_Z n m) n.

Definition ellipse_imag_coord_den_Z
  (two_den t_den one_num one_den t_num imag_den dir_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_den
    (ellipse_imag_beta_den_deg_Z n m) m.

Definition ellipse_shift_num_deg_Z (n m : Z) : Z :=
  rp_add_num_deg_Z
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m).

Definition ellipse_shift_den_deg_Z (n m : Z) : Z :=
  rp_add_den_deg_Z
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m).

Definition ellipse_x_shift_num_Z
  (one_num one_den two_num two_den t_num t_den real_num real_den imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    (ellipse_real_coord_num_Z one_num one_den t_num t_den real_num dir_x_num n m)
    (ellipse_real_coord_den_Z one_den t_den one_num t_num real_den dir_x_den n m)
    (ellipse_imag_coord_num_Z
       two_num two_den t_num t_den one_num one_den imag_num dir_y_num n m)
    (ellipse_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_y_den n m)
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m).

Definition ellipse_x_shift_den_Z
  (one_den two_den t_den one_num t_num real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    (ellipse_real_coord_den_Z one_den t_den one_num t_num real_den dir_x_den n m)
    (ellipse_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_y_den n m)
    (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_den_deg_Z n m).

Definition ellipse_y_shift_num_Z
  (one_num one_den two_num two_den t_num t_den real_num real_den imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    (ellipse_real_coord_num_Z one_num one_den t_num t_den real_num dir_y_num n m)
    (ellipse_real_coord_den_Z one_den t_den one_num t_num real_den dir_y_den n m)
    (ellipse_imag_coord_num_Z
       two_num two_den t_num t_den one_num one_den imag_num dir_x_num n m)
    (ellipse_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_x_den n m)
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m).

Definition ellipse_y_shift_den_Z
  (one_den two_den t_den one_num t_num real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    (ellipse_real_coord_den_Z one_den t_den one_num t_num real_den dir_y_den n m)
    (ellipse_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_x_den n m)
    (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_den_deg_Z n m).

Definition ellipse_out_num_deg_Z (n m : Z) : Z :=
  rp_add_num_deg_Z n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m).

Definition ellipse_out_den_deg_Z (n m : Z) : Z :=
  rp_add_den_deg_Z n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m).

Definition ellipse_out_x_num_Z
  (center_x_num center_x_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    center_x_num center_x_den
    (ellipse_x_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_x_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m).

Definition ellipse_out_x_den_Z
  (center_x_den one_den two_den t_den one_num t_num
   real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    center_x_den
    (ellipse_x_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    m (ellipse_shift_den_deg_Z n m).

Definition ellipse_out_y_num_Z
  (center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    center_y_num center_y_den
    (ellipse_y_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_y_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m).

Definition ellipse_out_y_den_Z
  (center_y_den one_den two_den t_den one_num t_num
   real_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    center_y_den
    (ellipse_y_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    m (ellipse_shift_den_deg_Z n m).

Definition rat_ellipse_param_result_Z
  (out_x_num out_x_den out_y_num out_y_den
   center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  out_x_num =
    ellipse_out_x_num_Z
      center_x_num center_x_den
      one_num one_den two_num two_den t_num t_den
      real_num real_den imag_num imag_den
      dir_x_num dir_x_den dir_y_num dir_y_den n m /\
  out_x_den =
    ellipse_out_x_den_Z
      center_x_den one_den two_den t_den one_num t_num
      real_den imag_den dir_x_den dir_y_den n m /\
  out_y_num =
    ellipse_out_y_num_Z
      center_y_num center_y_den
      one_num one_den two_num two_den t_num t_den
      real_num real_den imag_num imag_den
      dir_x_num dir_x_den dir_y_num dir_y_den n m /\
  out_y_den =
    ellipse_out_y_den_Z
      center_y_den one_den two_den t_den one_num t_num
      real_den imag_den dir_x_den dir_y_den n m.

Definition rat_ellipse_unit_spec_R
  (alpha_num alpha_den beta_num beta_den : list Z) : Prop :=
  forall x : R,
    ((poly_eval_R alpha_num x * poly_eval_R alpha_num x) *
       (poly_eval_R beta_den x * poly_eval_R beta_den x) +
     (poly_eval_R beta_num x * poly_eval_R beta_num x) *
       (poly_eval_R alpha_den x * poly_eval_R alpha_den x) =
     (poly_eval_R alpha_den x * poly_eval_R alpha_den x) *
       (poly_eval_R beta_den x * poly_eval_R beta_den x))%R.

Definition rat_ellipse_affine_point_spec_R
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

Definition rat_ellipse_point_spec_R
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   alpha_num alpha_den beta_num beta_den
   out_x_num out_x_den out_y_num out_y_den : list Z) : Prop :=
  rat_ellipse_unit_spec_R alpha_num alpha_den beta_num beta_den /\
  rat_ellipse_affine_point_spec_R
    center_x_num center_x_den center_y_num center_y_den
    real_num real_den imag_num imag_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    alpha_num alpha_den beta_num beta_den
    out_x_num out_x_den out_y_num out_y_den.

Definition rat_ellipse_param_point_spec_R
  (out_x_num out_x_den out_y_num out_y_den
   center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_ellipse_point_spec_R
    center_x_num center_x_den center_y_num center_y_den
    real_num real_den imag_num imag_den
    dir_x_num dir_x_den dir_y_num dir_y_den
    (ellipse_alpha_num_Z one_num one_den t_num t_den n m)
    (ellipse_alpha_den_Z one_den t_den one_num t_num n m)
    (ellipse_beta_num_Z two_num two_den t_num t_den one_num one_den n m)
    (ellipse_beta_den_Z two_den t_den one_num one_den t_num n m)
    out_x_num out_x_den out_y_num out_y_den.

Definition rat_ellipse_param_constants_spec_R
  (one_num one_den two_num two_den : list Z) : Prop :=
  rat_poly_one_spec_R one_num one_den /\
  rat_poly_two_spec_R two_num two_den.

Definition rat_ellipse_missed_point_spec_R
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

Definition rat_ellipse_conic_raw_rhs_R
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

Definition rat_ellipse_conic_raw_spec_R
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
    rat_ellipse_conic_raw_rhs_R
      center_x_num center_x_den center_y_num center_y_den
      real_num real_den imag_num imag_den
      dir_x_num dir_x_den dir_y_num dir_y_den
      x X Y.

Definition ellipse_square_num_Z (num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z num num n n.

Definition ellipse_square_den_Z (den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z den den m m.

Definition ellipse_square_num_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_num_deg_Z n m.

Definition ellipse_square_den_deg_Z (n m : Z) : Z :=
  rat_poly_square_general_den_deg_Z n m.

Definition ellipse_raw_b_base_num_Z
  (imag_num imag_den real_num real_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    (ellipse_square_num_Z imag_num n) (ellipse_square_den_Z imag_den m)
    (ellipse_square_num_Z real_num n) (ellipse_square_den_Z real_den m)
    (ellipse_square_num_deg_Z n m) (ellipse_square_den_deg_Z n m)
    (ellipse_square_num_deg_Z n m) (ellipse_square_den_deg_Z n m).

Definition ellipse_raw_b_base_den_Z
  (imag_den real_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    (ellipse_square_den_Z imag_den m) (ellipse_square_den_Z real_den m)
    (ellipse_square_den_deg_Z n m) (ellipse_square_den_deg_Z n m).

Definition ellipse_raw_b_base_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (ellipse_square_num_deg_Z n m) (ellipse_square_den_deg_Z n m)
    (ellipse_square_num_deg_Z n m) (ellipse_square_den_deg_Z n m).

Definition ellipse_raw_b_base_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (ellipse_square_num_deg_Z n m) (ellipse_square_den_deg_Z n m)
    (ellipse_square_num_deg_Z n m) (ellipse_square_den_deg_Z n m).

Definition ellipse_dir_xy_num_Z
  (dir_x_num dir_y_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z dir_x_num dir_y_num n n.

Definition ellipse_dir_xy_den_Z
  (dir_x_den dir_y_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z dir_x_den dir_y_den m m.

Definition ellipse_dir_xy_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z n m n m.

Definition ellipse_dir_xy_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z n m n m.

Definition ellipse_raw_b_scaled_num_Z
  (imag_num imag_den real_num real_den dir_x_num dir_y_num : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_raw_b_base_num_Z imag_num imag_den real_num real_den n m)
    (ellipse_dir_xy_num_Z dir_x_num dir_y_num n)
    (ellipse_raw_b_base_num_deg_Z n m)
    (ellipse_dir_xy_num_deg_Z n m).

Definition ellipse_raw_b_scaled_den_Z
  (imag_den real_den dir_x_den dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_raw_b_base_den_Z imag_den real_den n m)
    (ellipse_dir_xy_den_Z dir_x_den dir_y_den m)
    (ellipse_raw_b_base_den_deg_Z n m)
    (ellipse_dir_xy_den_deg_Z n m).

Definition ellipse_raw_b_scaled_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_b_base_num_deg_Z n m)
    (ellipse_raw_b_base_den_deg_Z n m)
    (ellipse_dir_xy_num_deg_Z n m)
    (ellipse_dir_xy_den_deg_Z n m).

Definition ellipse_raw_b_scaled_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_b_base_num_deg_Z n m)
    (ellipse_raw_b_base_den_deg_Z n m)
    (ellipse_dir_xy_num_deg_Z n m)
    (ellipse_dir_xy_den_deg_Z n m).

Definition ellipse_raw_b_num_Z
  (imag_num imag_den real_num real_den dir_x_num dir_y_num two_num : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_raw_b_scaled_num_Z imag_num imag_den real_num real_den dir_x_num dir_y_num n m)
    two_num (ellipse_raw_b_scaled_num_deg_Z n m) n.

Definition ellipse_raw_b_den_Z
  (imag_den real_den dir_x_den dir_y_den two_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_raw_b_scaled_den_Z imag_den real_den dir_x_den dir_y_den n m)
    two_den (ellipse_raw_b_scaled_den_deg_Z n m) m.

Definition ellipse_raw_b_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_b_scaled_num_deg_Z n m)
    (ellipse_raw_b_scaled_den_deg_Z n m) n m.

Definition ellipse_raw_b_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_b_scaled_num_deg_Z n m)
    (ellipse_raw_b_scaled_den_deg_Z n m) n m.

Definition ellipse_center_mul_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z n m n m.

Definition ellipse_center_mul_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z n m n m.

Definition ellipse_center_dot_num_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_num_deg_Z
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m)
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m).

Definition ellipse_center_dot_den_deg_Z (n m : Z) : Z :=
  rat_poly_add_general_den_deg_Z
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m)
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m).

Definition ellipse_center_dot_num_Z
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_num_Z
    (rat_poly_mul_general_num_Z dir_x_num cx_num n n)
    (rat_poly_mul_general_den_Z dir_x_den cx_den m m)
    (rat_poly_mul_general_num_Z dir_y_num cy_num n n)
    (rat_poly_mul_general_den_Z dir_y_den cy_den m m)
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m)
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m).

Definition ellipse_center_dot_den_Z
  (cx_den cy_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_add_general_den_Z
    (rat_poly_mul_general_den_Z dir_x_den cx_den m m)
    (rat_poly_mul_general_den_Z dir_y_den cy_den m m)
    (ellipse_center_mul_den_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m).

Definition ellipse_neg_center_dot_num_Z
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  poly_neg_Z
    (ellipse_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m).

Definition ellipse_neg_center_dot_den_Z
  (cx_den cy_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  ellipse_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m.

Definition ellipse_imag2_dir_x_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition ellipse_imag2_dir_x_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition ellipse_imag2_dir_x_num_Z
  (imag_num dir_x_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    dir_x_num (rat_poly_square_general_num_deg_Z n m) n.

Definition ellipse_imag2_dir_x_den_Z
  (imag_den dir_x_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (rat_poly_mul_general_den_Z imag_den imag_den m m)
    dir_x_den (rat_poly_square_general_den_deg_Z n m) m.

Definition rat_ellipse_conic_raw_d_left_ready_Z
  (cx_num cx_den cy_num cy_den
   imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    (ellipse_imag2_dir_x_num_Z imag_num dir_x_num n m)
    (ellipse_imag2_dir_x_den_Z imag_den dir_x_den n m)
    (ellipse_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (ellipse_imag2_dir_x_num_deg_Z n m)
    (ellipse_imag2_dir_x_den_deg_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition rat_ellipse_conic_raw_d_left_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "neg_center_dot"))
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m)
    (ellipse_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_linear_center"))
    (rat_poly_general_num_deg_Z
       (ellipse_imag2_dir_x_num_deg_Z n m)
       (ellipse_center_dot_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_imag2_dir_x_den_deg_Z n m)
       (ellipse_center_dot_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "tmp2"))
    (rat_poly_mul_general_num_deg_Z
       (ellipse_imag2_dir_x_num_deg_Z n m)
       (ellipse_imag2_dir_x_den_deg_Z n m)
       (ellipse_center_dot_num_deg_Z n m)
       (ellipse_center_dot_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (ellipse_imag2_dir_x_num_deg_Z n m)
       (ellipse_imag2_dir_x_den_deg_Z n m)
       (ellipse_center_dot_num_deg_Z n m)
       (ellipse_center_dot_den_deg_Z n m)).

Definition ellipse_center_cross_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m)
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m).

Definition ellipse_center_cross_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m)
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m).

Definition ellipse_center_cross_num_Z
  (cx_num cx_den cy_num cy_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    (rat_poly_mul_general_num_Z dir_y_num cx_num n n)
    (rat_poly_mul_general_den_Z dir_y_den cx_den m m)
    (rat_poly_mul_general_num_Z dir_x_num cy_num n n)
    (rat_poly_mul_general_den_Z dir_x_den cy_den m m)
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m)
    (ellipse_center_mul_num_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m).

Definition ellipse_center_cross_den_Z
  (cx_den cy_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    (rat_poly_mul_general_den_Z dir_y_den cx_den m m)
    (rat_poly_mul_general_den_Z dir_x_den cy_den m m)
    (ellipse_center_mul_den_deg_Z n m)
    (ellipse_center_mul_den_deg_Z n m).

Definition ellipse_real2_dir_y_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition ellipse_real2_dir_y_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m.

Definition ellipse_real2_dir_y_num_Z
  (real_num dir_y_num : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (rat_poly_mul_general_num_Z real_num real_num n n)
    dir_y_num (rat_poly_square_general_num_deg_Z n m) n.

Definition ellipse_real2_dir_y_den_Z
  (real_den dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (rat_poly_mul_general_den_Z real_den real_den m m)
    dir_y_den (rat_poly_square_general_den_deg_Z n m) m.

Definition ellipse_raw_d_core_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_imag2_dir_x_num_deg_Z n m)
    (ellipse_imag2_dir_x_den_deg_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_raw_d_core_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_imag2_dir_x_num_deg_Z n m)
    (ellipse_imag2_dir_x_den_deg_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_raw_d_left_core_num_Z
  (cx_num cx_den cy_num cy_den
   imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_imag2_dir_x_num_Z imag_num dir_x_num n m)
    (ellipse_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_imag2_dir_x_num_deg_Z n m)
    (ellipse_center_dot_num_deg_Z n m).

Definition ellipse_raw_d_left_core_den_Z
  (cx_den cy_den imag_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_imag2_dir_x_den_Z imag_den dir_x_den n m)
    (ellipse_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (ellipse_imag2_dir_x_den_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m).

Definition ellipse_raw_d_right_core_num_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_real2_dir_y_num_Z real_num dir_y_num n m)
    (ellipse_center_cross_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_real2_dir_y_num_deg_Z n m)
    (ellipse_center_cross_num_deg_Z n m).

Definition ellipse_raw_d_right_core_den_Z
  (cx_den cy_den real_den dir_x_den dir_y_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_real2_dir_y_den_Z real_den dir_y_den n m)
    (ellipse_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (ellipse_real2_dir_y_den_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m).

Definition ellipse_raw_d_term_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m) n m.

Definition ellipse_raw_d_term_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m) n m.

Definition ellipse_raw_d_left_num_Z
  (cx_num cx_den cy_num cy_den
   imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den
   two_num : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_raw_d_left_core_num_Z
       cx_num cx_den cy_num cy_den
       imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    two_num (ellipse_raw_d_core_num_deg_Z n m) n.

Definition ellipse_raw_d_left_den_Z
  (cx_den cy_den imag_den dir_x_den dir_y_den two_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_raw_d_left_core_den_Z
       cx_den cy_den imag_den dir_x_den dir_y_den n m)
    two_den (ellipse_raw_d_core_den_deg_Z n m) m.

Definition ellipse_raw_d_right_num_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den
   two_num : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_num_Z
    (ellipse_raw_d_right_core_num_Z
       cx_num cx_den cy_num cy_den
       real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    two_num (ellipse_raw_d_core_num_deg_Z n m) n.

Definition ellipse_raw_d_right_den_Z
  (cx_den cy_den real_den dir_x_den dir_y_den two_den : list Z)
  (n m : Z) : list Z :=
  rat_poly_mul_general_den_Z
    (ellipse_raw_d_right_core_den_Z
       cx_den cy_den real_den dir_x_den dir_y_den n m)
    two_den (ellipse_raw_d_core_den_deg_Z n m) m.

Definition ellipse_raw_d_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    (ellipse_raw_d_term_num_deg_Z n m)
    (ellipse_raw_d_term_den_deg_Z n m)
    (ellipse_raw_d_term_num_deg_Z n m)
    (ellipse_raw_d_term_den_deg_Z n m).

Definition ellipse_raw_d_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    (ellipse_raw_d_term_num_deg_Z n m)
    (ellipse_raw_d_term_den_deg_Z n m)
    (ellipse_raw_d_term_num_deg_Z n m)
    (ellipse_raw_d_term_den_deg_Z n m).

Definition rat_ellipse_conic_raw_d_seed_resources_Z
  (ws : addr) (n m : Z) : Assertion :=
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_d_left_seed"))
    (rat_poly_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (rat_poly_square_general_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw_d_left_seed"))
    (ellipse_imag2_dir_x_num_deg_Z n m)
    (ellipse_imag2_dir_x_den_deg_Z n m).

Definition rat_ellipse_conic_raw_d_ready_Z
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den two_num two_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    (rat_poly_mul_general_den_Z imag_den imag_den m m)
    dir_x_num dir_x_den
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (rat_poly_mul_general_num_Z real_num real_num n n)
    (rat_poly_mul_general_den_Z real_den real_den m m)
    dir_y_num dir_y_den
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_imag2_dir_x_num_Z imag_num dir_x_num n m)
    (ellipse_imag2_dir_x_den_Z imag_den dir_x_den n m)
    (ellipse_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (ellipse_imag2_dir_x_num_deg_Z n m)
    (ellipse_imag2_dir_x_den_deg_Z n m)
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_real2_dir_y_num_Z real_num dir_y_num n m)
    (ellipse_real2_dir_y_den_Z real_den dir_y_den n m)
    (ellipse_center_cross_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m)
    (ellipse_real2_dir_y_num_deg_Z n m)
    (ellipse_real2_dir_y_den_deg_Z n m)
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_raw_d_left_core_num_Z
       cx_num cx_den cy_num cy_den
       imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_raw_d_left_core_den_Z
       cx_den cy_den imag_den dir_x_den dir_y_den n m)
    two_num two_den
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_raw_d_right_core_num_Z
       cx_num cx_den cy_num cy_den
       real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_raw_d_right_core_den_Z
       cx_den cy_den real_den dir_x_den dir_y_den n m)
    two_num two_den
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m) n m /\
  rat_poly_sub_general_call_ready_Z
    (ellipse_raw_d_left_num_Z
       cx_num cx_den cy_num cy_den
       imag_num imag_den dir_x_num dir_x_den dir_y_num dir_y_den
       two_num n m)
    (ellipse_raw_d_left_den_Z
       cx_den cy_den imag_den dir_x_den dir_y_den two_den n m)
    (ellipse_raw_d_right_num_Z
       cx_num cx_den cy_num cy_den
       real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den
       two_num n m)
    (ellipse_raw_d_right_den_Z
       cx_den cy_den real_den dir_x_den dir_y_den two_den n m)
    (ellipse_raw_d_term_num_deg_Z n m)
    (ellipse_raw_d_term_den_deg_Z n m)
    (ellipse_raw_d_term_num_deg_Z n m)
    (ellipse_raw_d_term_den_deg_Z n m).

Definition rat_ellipse_conic_raw_d_resources_Z
  (ws : addr)
  (cx_num cx_den cy_num cy_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den two_num two_den : list Z)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "neg_center_dot"))
    (ellipse_center_dot_num_deg_Z n m)
    (ellipse_center_dot_den_deg_Z n m)
    (ellipse_neg_center_dot_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_neg_center_dot_den_Z cx_den cy_den dir_x_den dir_y_den n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "center_cross"))
    (ellipse_center_cross_num_deg_Z n m)
    (ellipse_center_cross_den_deg_Z n m)
    (ellipse_center_cross_num_Z
       cx_num cx_den cy_num cy_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_center_cross_den_Z cx_den cy_den dir_x_den dir_y_den n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_d_left_seed"))
    (rat_poly_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (rat_poly_square_general_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw_d_left_seed"))
    (ellipse_imag2_dir_x_num_deg_Z n m)
    (ellipse_imag2_dir_x_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_d_left_core"))
    (rat_poly_general_num_deg_Z
       (ellipse_imag2_dir_x_num_deg_Z n m)
       (ellipse_center_dot_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_imag2_dir_x_den_deg_Z n m)
       (ellipse_center_dot_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw_d_left_core"))
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_d_left_two"))
    (rat_poly_general_num_deg_Z (ellipse_raw_d_core_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_raw_d_core_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw_d_left"))
    (ellipse_raw_d_term_num_deg_Z n m)
    (ellipse_raw_d_term_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_d_right_seed"))
    (rat_poly_general_num_deg_Z (rat_poly_square_general_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (rat_poly_square_general_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw_d_right_seed"))
    (ellipse_real2_dir_y_num_deg_Z n m)
    (ellipse_real2_dir_y_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_d_right_core"))
    (rat_poly_general_num_deg_Z
       (ellipse_real2_dir_y_num_deg_Z n m)
       (ellipse_center_cross_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_real2_dir_y_den_deg_Z n m)
       (ellipse_center_cross_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw_d_right_core"))
    (ellipse_raw_d_core_num_deg_Z n m)
    (ellipse_raw_d_core_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_d_right_two"))
    (rat_poly_general_num_deg_Z (ellipse_raw_d_core_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_raw_d_core_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw_d_right"))
    (ellipse_raw_d_term_num_deg_Z n m)
    (ellipse_raw_d_term_den_deg_Z n m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_raw_d"))
    (rat_poly_general_num_deg_Z
       (ellipse_raw_d_term_num_deg_Z n m)
       (ellipse_raw_d_term_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_raw_d_term_den_deg_Z n m)
       (ellipse_raw_d_term_den_deg_Z n m))
    (ellipse_raw_d_num_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw" .ₛ "D"))
    (ellipse_raw_d_num_deg_Z n m)
    (ellipse_raw_d_den_deg_Z n m).

Definition rat_ellipse_conic_raw_c_ready_Z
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

Definition rat_ellipse_conic_raw_c_resources_Z
  (ws : addr)
  (real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "imag2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_mul_general_num_Z imag_num imag_num n n)
    (rat_poly_mul_general_den_Z imag_den imag_den m m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "real2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_mul_general_num_Z real_num real_num n n)
    (rat_poly_mul_general_den_Z real_den real_den m m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "dir_y2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_mul_general_num_Z dir_y_num dir_y_num n n)
    (rat_poly_mul_general_den_Z dir_y_den dir_y_den m m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "dir_x2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (rat_poly_mul_general_num_Z dir_x_num dir_x_num n n)
    (rat_poly_mul_general_den_Z dir_x_den dir_x_den m m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_mul_raw_c1"))
    (rat_poly_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_mul_raw_c2"))
    (rat_poly_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_add_raw_c"))
    (rat_poly_general_num_deg_Z
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_mul_general_num_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_general_den_deg_Z
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_mul_general_den_deg_Z
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)
          (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_add_general_num_deg_Z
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
           (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "op_scaled_dir"))
    (rat_poly_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z
       (rat_poly_square_general_den_deg_Z n m) m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw_c_left"))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw_c_right"))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "tmp1"))
    (rat_poly_mul_general_num_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       n m)
    (rat_poly_mul_general_den_deg_Z
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)
       n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_conic_workspace" ->ₛ "raw" .ₛ "C"))
    (rat_poly_add_general_num_deg_Z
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
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_add_general_den_deg_Z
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
          (rat_poly_square_general_den_deg_Z n m))).

Definition ellipse_missed_real_num_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_num_deg_Z n m n m.

Definition ellipse_missed_real_den_deg_Z (n m : Z) : Z :=
  rat_poly_mul_general_den_deg_Z n m n m.

Definition ellipse_missed_out_num_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_num_deg_Z
    n m (ellipse_missed_real_num_deg_Z n m)
    (ellipse_missed_real_den_deg_Z n m).

Definition ellipse_missed_out_den_deg_Z (n m : Z) : Z :=
  rat_poly_sub_general_den_deg_Z
    n m (ellipse_missed_real_num_deg_Z n m)
    (ellipse_missed_real_den_deg_Z n m).

Definition ellipse_missed_real_x_num_Z
  (real_num dir_x_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z real_num dir_x_num n n.

Definition ellipse_missed_real_x_den_Z
  (real_den dir_x_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z real_den dir_x_den m m.

Definition ellipse_missed_real_y_num_Z
  (real_num dir_y_num : list Z) (n : Z) : list Z :=
  rat_poly_mul_general_num_Z real_num dir_y_num n n.

Definition ellipse_missed_real_y_den_Z
  (real_den dir_y_den : list Z) (m : Z) : list Z :=
  rat_poly_mul_general_den_Z real_den dir_y_den m m.

Definition ellipse_missed_out_x_num_Z
  (center_x_num center_x_den real_num real_den
   dir_x_num dir_x_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    center_x_num center_x_den
    (ellipse_missed_real_x_num_Z real_num dir_x_num n)
    (ellipse_missed_real_x_den_Z real_den dir_x_den m)
    n m (ellipse_missed_real_num_deg_Z n m)
    (ellipse_missed_real_den_deg_Z n m).

Definition ellipse_missed_out_x_den_Z
  (center_x_den real_den dir_x_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    center_x_den
    (ellipse_missed_real_x_den_Z real_den dir_x_den m)
    m (ellipse_missed_real_den_deg_Z n m).

Definition ellipse_missed_out_y_num_Z
  (center_y_num center_y_den real_num real_den
   dir_y_num dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_num_Z
    center_y_num center_y_den
    (ellipse_missed_real_y_num_Z real_num dir_y_num n)
    (ellipse_missed_real_y_den_Z real_den dir_y_den m)
    n m (ellipse_missed_real_num_deg_Z n m)
    (ellipse_missed_real_den_deg_Z n m).

Definition ellipse_missed_out_y_den_Z
  (center_y_den real_den dir_y_den : list Z) (n m : Z) : list Z :=
  rat_poly_sub_general_den_Z
    center_y_den
    (ellipse_missed_real_y_den_Z real_den dir_y_den m)
    m (ellipse_missed_real_den_deg_Z n m).

Definition rat_ellipse_missed_point_call_ready_Z
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_mul_general_call_ready_Z
    real_num real_den dir_x_num dir_x_den n m n m /\
  rat_poly_mul_general_call_ready_Z
    real_num real_den dir_y_num dir_y_den n m n m /\
  rat_poly_sub_general_call_ready_Z
    center_x_num center_x_den
    (ellipse_missed_real_x_num_Z real_num dir_x_num n)
    (ellipse_missed_real_x_den_Z real_den dir_x_den m)
    n m (ellipse_missed_real_num_deg_Z n m)
    (ellipse_missed_real_den_deg_Z n m) /\
  rat_poly_sub_general_call_ready_Z
    center_y_num center_y_den
    (ellipse_missed_real_y_num_Z real_num dir_y_num n)
    (ellipse_missed_real_y_den_Z real_den dir_y_den m)
    n m (ellipse_missed_real_num_deg_Z n m)
    (ellipse_missed_real_den_deg_Z n m).

Definition ellipse_unit_param_complete_R : Prop :=
  forall alpha beta : R,
    (alpha * alpha + beta * beta = 1)%R ->
    ((alpha = (-1)%R /\ beta = 0%R) \/
     exists t : R,
       alpha = ((1 - t * t) / (1 + t * t))%R /\
       beta = ((2 * t) / (1 + t * t))%R).

Definition rat_poly_binary_workspace_core_undef_exists_Z_late_unused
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

Definition rat_poly_binary_workspace_tmp_undef_exists_Z_late_unused
  (ws : addr) (target_num_deg target_den_deg tmp_len : Z) : Assertion :=
  EX sub_tmp1 : addr, EX sub_tmp2 : addr,
    rat_poly_binary_workspace_core_undef_exists_Z
      ws target_num_deg target_den_deg **
    &(ws # "rat_poly_binary_workspace" ->ₛ"sub_tmp1") # Ptr |-> sub_tmp1 **
    &(ws # "rat_poly_binary_workspace" ->ₛ"sub_tmp2") # Ptr |-> sub_tmp2 **
    IntArray.undef_full sub_tmp1 tmp_len **
    IntArray.undef_full sub_tmp2 tmp_len.

Definition rat_poly_binary_workspace_core_store_exists_Z_late_unused
  (ws : addr) : Assertion :=
  rat_poly_store_exists_Z (&(ws # "rat_poly_binary_workspace" ->ₛ"lhs")) **
  rat_poly_store_exists_Z (&(ws # "rat_poly_binary_workspace" ->ₛ"rhs")).

Definition rat_poly_binary_workspace_tmp_store_exists_Z_late_unused
  (ws : addr) : Assertion :=
  EX sub_tmp1 : addr, EX sub_tmp2 : addr,
  EX tmp_len1 : Z, EX tmp_len2 : Z,
  EX tmp_val1 : list Z, EX tmp_val2 : list Z,
    rat_poly_binary_workspace_core_store_exists_Z ws **
    &(ws # "rat_poly_binary_workspace" ->ₛ"sub_tmp1") # Ptr |-> sub_tmp1 **
    &(ws # "rat_poly_binary_workspace" ->ₛ"sub_tmp2") # Ptr |-> sub_tmp2 **
    IntArray.full sub_tmp1 tmp_len1 tmp_val1 **
    IntArray.full sub_tmp2 tmp_len2 tmp_val2.

Definition rat_ellipse_addsub_tmp_len_Z (an am bn bm : Z) : Z :=
  rat_poly_general_num_deg_Z an bn + rat_poly_general_den_deg_Z am bm - 1.

Definition rat_ellipse_param_call_ready_Z
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_square_general_call_ready_Z t_num t_den n m /\
  rat_poly_add_general_call_ready_Z
    one_num one_den
    (ellipse_t2_num_Z t_num n) (ellipse_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_sub_general_call_ready_Z
    one_num one_den
    (ellipse_t2_num_Z t_num n) (ellipse_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z two_num two_den t_num t_den n m n m /\
  rat_poly_div_general_call_ready_Z
    (ellipse_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_minus_t2_den_Z one_den t_den n m)
    (ellipse_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_plus_t2_den_Z one_den t_den n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m) /\
  rat_poly_div_general_call_ready_Z
    (ellipse_two_t_num_Z two_num t_num n)
    (ellipse_two_t_den_Z two_den t_den m)
    (ellipse_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_plus_t2_den_Z one_den t_den n m)
    (ellipse_two_t_num_deg_Z n)
    (ellipse_two_t_den_deg_Z m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_alpha_num_Z one_num one_den t_num t_den n m)
    (ellipse_alpha_den_Z one_den t_den one_num t_num n m)
    real_num real_den
    (ellipse_alpha_num_deg_Z n m) (ellipse_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_beta_num_Z two_num two_den t_num t_den one_num one_den n m)
    (ellipse_beta_den_Z two_den t_den one_num one_den t_num n m)
    imag_num imag_den
    (ellipse_beta_num_deg_Z n m) (ellipse_beta_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    (ellipse_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_x_num dir_x_den
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    (ellipse_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_y_num dir_y_den
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m /\
  rat_poly_sub_general_call_ready_Z
    (ellipse_real_coord_num_Z one_num one_den t_num t_den real_num dir_x_num n m)
    (ellipse_real_coord_den_Z one_den t_den one_num t_num real_den dir_x_den n m)
    (ellipse_imag_coord_num_Z two_num two_den t_num t_den one_num one_den imag_num dir_y_num n m)
    (ellipse_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_y_den n m)
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) /\
  rat_poly_add_general_call_ready_Z
    center_x_num center_x_den
    (ellipse_x_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_x_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    (ellipse_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_y_num dir_y_den
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    (ellipse_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_x_num dir_x_den
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m /\
  rat_poly_add_general_call_ready_Z
    (ellipse_real_coord_num_Z one_num one_den t_num t_den real_num dir_y_num n m)
    (ellipse_real_coord_den_Z one_den t_den one_num t_num real_den dir_y_den n m)
    (ellipse_imag_coord_num_Z two_num two_den t_num t_den one_num one_den imag_num dir_x_num n m)
    (ellipse_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_x_den n m)
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) /\
  rat_poly_add_general_call_ready_Z
    center_y_num center_y_den
    (ellipse_y_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_y_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m).

Definition rat_ellipse_param_after_t2_ready_Z
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Prop :=
  rat_poly_add_general_call_ready_Z
    one_num one_den
    (ellipse_t2_num_Z t_num n) (ellipse_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_sub_general_call_ready_Z
    one_num one_den
    (ellipse_t2_num_Z t_num n) (ellipse_t2_den_Z t_den m)
    n m (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    two_num two_den t_num t_den n m n m /\
  rat_poly_div_general_call_ready_Z
    (ellipse_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_minus_t2_den_Z one_den t_den n m)
    (ellipse_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_plus_t2_den_Z one_den t_den n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m) /\
  rat_poly_div_general_call_ready_Z
    (ellipse_two_t_num_Z two_num t_num n)
    (ellipse_two_t_den_Z two_den t_den m)
    (ellipse_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_plus_t2_den_Z one_den t_den n m)
    (ellipse_two_t_num_deg_Z n)
    (ellipse_two_t_den_deg_Z m)
    (ellipse_one_plus_t2_num_deg_Z n m)
    (ellipse_one_plus_t2_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_alpha_num_Z one_num one_den t_num t_den n m)
    (ellipse_alpha_den_Z one_den t_den one_num t_num n m)
    real_num real_den
    (ellipse_alpha_num_deg_Z n m) (ellipse_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_beta_num_Z two_num two_den t_num t_den one_num one_den n m)
    (ellipse_beta_den_Z two_den t_den one_num one_den t_num n m)
    imag_num imag_den
    (ellipse_beta_num_deg_Z n m) (ellipse_beta_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    (ellipse_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_x_num dir_x_den
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    (ellipse_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_y_num dir_y_den
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m /\
  rat_poly_sub_general_call_ready_Z
    (ellipse_real_coord_num_Z one_num one_den t_num t_den real_num dir_x_num n m)
    (ellipse_real_coord_den_Z one_den t_den one_num t_num real_den dir_x_den n m)
    (ellipse_imag_coord_num_Z two_num two_den t_num t_den one_num one_den imag_num dir_y_num n m)
    (ellipse_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_y_den n m)
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) /\
  rat_poly_add_general_call_ready_Z
    center_x_num center_x_den
    (ellipse_x_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_x_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_real_alpha_num_Z one_num one_den t_num t_den real_num n m)
    (ellipse_real_alpha_den_Z one_den t_den one_num t_num real_den n m)
    dir_y_num dir_y_den
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) n m /\
  rat_poly_mul_general_call_ready_Z
    (ellipse_imag_beta_num_Z two_num two_den t_num t_den one_num one_den imag_num n m)
    (ellipse_imag_beta_den_Z two_den t_den one_num one_den t_num imag_den n m)
    dir_x_num dir_x_den
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) n m /\
  rat_poly_add_general_call_ready_Z
    (ellipse_real_coord_num_Z one_num one_den t_num t_den real_num dir_y_num n m)
    (ellipse_real_coord_den_Z one_den t_den one_num t_num real_den dir_y_den n m)
    (ellipse_imag_coord_num_Z two_num two_den t_num t_den one_num one_den imag_num dir_x_num n m)
    (ellipse_imag_coord_den_Z two_den t_den one_num one_den t_num imag_den dir_x_den n m)
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) /\
  rat_poly_add_general_call_ready_Z
    center_y_num center_y_den
    (ellipse_y_shift_num_Z
       one_num one_den two_num two_den t_num t_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den n m)
    (ellipse_y_shift_den_Z
       one_den two_den t_den one_num t_num
       real_den imag_den dir_x_den dir_y_den n m)
    n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m).

Definition rat_ellipse_param_workspace_undef_Z (ws : addr) (n m : Z) : Assertion :=
  rat_point_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"out"))
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m)
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"t2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"one_plus_t2"))
    (ellipse_one_plus_t2_num_deg_Z n m) (ellipse_one_plus_t2_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"one_minus_t2"))
    (ellipse_one_plus_t2_num_deg_Z n m) (ellipse_one_plus_t2_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"alpha"))
    (rat_poly_div_general_num_deg_Z
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_div_general_den_deg_Z
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"beta"))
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
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"real_alpha"))
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"imag_beta"))
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"real_x"))
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"imag_x"))
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"real_y"))
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"imag_y"))
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"x_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"y_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_t2"))
    n m **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_one_plus_t2"))
    (rat_poly_general_num_deg_Z n (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (rat_poly_square_general_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z n m
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_one_minus_t2"))
    (rat_poly_general_num_deg_Z n (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (rat_poly_square_general_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z n m
       (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_alpha"))
    (rat_poly_general_num_deg_Z
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_general_den_deg_Z
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_beta"))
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
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_real_alpha"))
    (rat_poly_general_num_deg_Z (ellipse_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_imag_beta"))
    (rat_poly_general_num_deg_Z (ellipse_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_real_x"))
    (rat_poly_general_num_deg_Z (ellipse_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_imag_x"))
    (rat_poly_general_num_deg_Z (ellipse_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_x_shift"))
    (rat_poly_general_num_deg_Z (ellipse_real_coord_num_deg_Z n m) (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (ellipse_real_coord_den_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_out_x"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_real_y"))
    (rat_poly_general_num_deg_Z (ellipse_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_imag_y"))
    (rat_poly_general_num_deg_Z (ellipse_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_y_shift"))
    (rat_poly_general_num_deg_Z (ellipse_real_coord_num_deg_Z n m) (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (ellipse_real_coord_den_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_out_y"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)).

Definition rat_ellipse_param_after_t2_workspace_Z
  (ws : addr) (t_num t_den : list Z) (n m : Z) : Assertion :=
  rat_point_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"out"))
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m)
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"t2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (ellipse_t2_num_Z t_num n)
    (ellipse_t2_den_Z t_den m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"one_plus_t2"))
    (rat_poly_add_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"one_minus_t2"))
    (rat_poly_sub_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_sub_general_den_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"alpha"))
    (rat_poly_div_general_num_deg_Z
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_div_general_den_deg_Z
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"beta"))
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
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"real_alpha"))
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"imag_beta"))
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"real_x"))
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"imag_x"))
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"real_y"))
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"imag_y"))
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"x_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"y_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_t2")) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_one_plus_t2"))
    (rat_poly_general_num_deg_Z n (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_one_minus_t2"))
    (rat_poly_general_num_deg_Z n (rat_poly_square_general_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_sub_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_alpha"))
    (rat_poly_general_num_deg_Z (ellipse_one_plus_t2_num_deg_Z n m) (ellipse_one_plus_t2_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (ellipse_one_plus_t2_den_deg_Z n m) (ellipse_one_plus_t2_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_beta"))
    (rat_poly_general_num_deg_Z (ellipse_two_t_num_deg_Z n) (ellipse_one_plus_t2_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (ellipse_two_t_den_deg_Z m) (ellipse_one_plus_t2_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_real_alpha"))
    (rat_poly_general_num_deg_Z (ellipse_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_imag_beta"))
    (rat_poly_general_num_deg_Z (ellipse_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_real_x"))
    (rat_poly_general_num_deg_Z (ellipse_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_imag_x"))
    (rat_poly_general_num_deg_Z (ellipse_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_x_shift"))
    (rat_poly_general_num_deg_Z (ellipse_real_coord_num_deg_Z n m) (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (ellipse_real_coord_den_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_out_x"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_real_y"))
    (rat_poly_general_num_deg_Z (ellipse_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_imag_y"))
    (rat_poly_general_num_deg_Z (ellipse_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_y_shift"))
    (rat_poly_general_num_deg_Z (ellipse_real_coord_num_deg_Z n m) (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z (ellipse_real_coord_den_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_out_y"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)).

Definition rat_ellipse_param_workspace_result_Z
  (ws : addr)
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
    rat_poly_store_value_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"out" .ₛ"x"))
      (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m)
      (ellipse_out_x_num_Z
         center_x_num center_x_den
         one_num one_den two_num two_den t_num t_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den n m)
      (ellipse_out_x_den_Z
         center_x_den one_den two_den t_den one_num t_num
         real_den imag_den dir_x_den dir_y_den n m) **
    rat_poly_store_value_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"out" .ₛ"y"))
      (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m)
      (ellipse_out_y_num_Z
         center_y_num center_y_den
         one_num one_den two_num two_den t_num t_den
         real_num real_den imag_num imag_den
         dir_x_num dir_x_den dir_y_num dir_y_den n m)
      (ellipse_out_y_den_Z
         center_y_den one_den two_den t_den one_num t_num
         real_den imag_den dir_x_den dir_y_den n m) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"t2")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"one_plus_t2")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"one_minus_t2")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"two_t")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"alpha")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"beta")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"real_alpha")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"imag_beta")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"real_x")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"imag_x")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"real_y")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"imag_y")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"x_shift")) **
    rat_poly_store_exists_Z (&(ws # "rat_ellipse_param_workspace" ->ₛ"y_shift")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_t2")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_one_plus_t2")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_one_minus_t2")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_two_t")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_alpha")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_beta")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_real_alpha")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_imag_beta")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_real_x")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_imag_x")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_x_shift")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_out_x")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_real_y")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_imag_y")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_y_shift")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_out_y")).

Definition rat_ellipse_param_call_frame_Z
  (ws e t one two : addr)
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
  rat_poly_store_value_exists_Z
    (&(e # "rat_ellipse" ->ₛ"center" .ₛ"x"))
    n m center_x_num center_x_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_ellipse" ->ₛ"center" .ₛ"y"))
    n m center_y_num center_y_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_ellipse" ->ₛ"real_scale"))
    n m real_num real_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_ellipse" ->ₛ"imag_scale"))
    n m imag_num imag_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_ellipse" ->ₛ"dir_x"))
    n m dir_x_num dir_x_den **
  rat_poly_store_value_exists_Z
    (&(e # "rat_ellipse" ->ₛ"dir_y"))
    n m dir_y_num dir_y_den **
  rat_poly_store_value_exists_Z t n m t_num t_den **
  rat_poly_store_value_exists_Z one n m one_num one_den **
  rat_poly_store_value_exists_Z two n m two_num two_den **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"two_t"))
    (rat_poly_mul_general_num_deg_Z n m n m)
    (rat_poly_mul_general_den_deg_Z n m n m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ"op_two_t"))
    (rat_poly_general_num_deg_Z n n)
    (rat_poly_general_den_deg_Z m m) **
  rat_ellipse_param_workspace_undef_Z ws n m.

Definition rat_ellipse_param_after_addsub_workspace_Z
  (ws : addr) (one_num one_den t_num t_den : list Z) (n m : Z) : Assertion :=
  rat_point_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out"))
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m)
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "t2"))
    (rat_poly_square_general_num_deg_Z n m)
    (rat_poly_square_general_den_deg_Z n m)
    (ellipse_t2_num_Z t_num n)
    (ellipse_t2_den_Z t_den m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "one_plus_t2"))
    (rat_poly_add_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_add_general_den_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (ellipse_one_plus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_plus_t2_den_Z one_den t_den n m) **
  rat_poly_store_value_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "one_minus_t2"))
    (rat_poly_sub_general_num_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (rat_poly_sub_general_den_deg_Z
       n m (rat_poly_square_general_num_deg_Z n m)
       (rat_poly_square_general_den_deg_Z n m))
    (ellipse_one_minus_t2_num_Z one_num one_den t_num t_den n m)
    (ellipse_one_minus_t2_den_Z one_den t_den n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "alpha"))
    (ellipse_alpha_num_deg_Z n m) (ellipse_alpha_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "beta"))
    (ellipse_beta_num_deg_Z n m) (ellipse_beta_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_alpha"))
    (ellipse_real_alpha_num_deg_Z n m) (ellipse_real_alpha_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_beta"))
    (ellipse_imag_beta_num_deg_Z n m) (ellipse_imag_beta_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_x"))
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_x"))
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_y"))
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_y"))
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "x_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "y_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_t2")) **
  rat_poly_binary_workspace_tmp_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_one_plus_t2")) **
  rat_poly_binary_workspace_tmp_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_one_minus_t2")) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_alpha"))
    (rat_poly_general_num_deg_Z
       (rat_poly_sub_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_num_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m)))
    (rat_poly_general_den_deg_Z
       (rat_poly_sub_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))
       (rat_poly_add_general_den_deg_Z
          n m (rat_poly_square_general_num_deg_Z n m)
          (rat_poly_square_general_den_deg_Z n m))) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_beta"))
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
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_real_alpha"))
    (rat_poly_general_num_deg_Z (ellipse_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_imag_beta"))
    (rat_poly_general_num_deg_Z (ellipse_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_real_x"))
    (rat_poly_general_num_deg_Z (ellipse_real_alpha_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_real_alpha_den_deg_Z n m) m) **
  rat_poly_binary_workspace_core_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_imag_x"))
    (rat_poly_general_num_deg_Z (ellipse_imag_beta_num_deg_Z n m) n)
    (rat_poly_general_den_deg_Z (ellipse_imag_beta_den_deg_Z n m) m) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_x_shift"))
    (rat_poly_general_num_deg_Z
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_x"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)) **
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
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)).

Definition rat_ellipse_param_result_frame_Z
  (ws e t one two : addr)
  (center_x_num center_x_den center_y_num center_y_den
   one_num one_den two_num two_den t_num t_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den : list Z)
  (n m : Z) : Assertion :=
    “rat_ellipse_param_point_spec_R
        (ellipse_out_x_num_Z
           center_x_num center_x_den
           one_num one_den two_num two_den t_num t_den
           real_num real_den imag_num imag_den
           dir_x_num dir_x_den dir_y_num dir_y_den n m)
        (ellipse_out_x_den_Z
           center_x_den one_den two_den t_den one_num t_num
           real_den imag_den dir_x_den dir_y_den n m)
        (ellipse_out_y_num_Z
           center_y_num center_y_den
           one_num one_den two_num two_den t_num t_den
           real_num real_den imag_num imag_den
           dir_x_num dir_x_den dir_y_num dir_y_den n m)
        (ellipse_out_y_den_Z
           center_y_den one_den two_den t_den one_num t_num
           real_den imag_den dir_x_den dir_y_den n m)
        center_x_num center_x_den center_y_num center_y_den
        one_num one_den two_num two_den t_num t_den
        real_num real_den imag_num imag_den
        dir_x_num dir_x_den dir_y_num dir_y_den n m ”&&
    rat_ellipse_param_workspace_result_Z
      ws
      center_x_num center_x_den center_y_num center_y_den
      one_num one_den two_num two_den t_num t_den
      real_num real_den imag_num imag_den
      dir_x_num dir_x_den dir_y_num dir_y_den
      n m **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"center" .ₛ"x"))
      n m center_x_num center_x_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"center" .ₛ"y"))
      n m center_y_num center_y_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"real_scale"))
      n m real_num real_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"imag_scale"))
      n m imag_num imag_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"dir_x"))
      n m dir_x_num dir_x_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"dir_y"))
      n m dir_y_num dir_y_den **
    rat_poly_store_value_exists_Z one n m one_num one_den **
    rat_poly_store_value_exists_Z two n m two_num two_den **
    rat_poly_store_value_exists_Z t n m t_num t_den.

Definition rat_ellipse_missed_point_result_frame_Z
  (ws e zero : addr)
  (center_x_num center_x_den center_y_num center_y_den
   real_num real_den imag_num imag_den
   dir_x_num dir_x_den dir_y_num dir_y_den
   zero_num zero_den : list Z)
  (n m : Z) : Assertion :=
    “rat_ellipse_missed_point_spec_R
        center_x_num center_x_den center_y_num center_y_den
        real_num real_den
        dir_x_num dir_x_den dir_y_num dir_y_den
        (ellipse_missed_out_x_num_Z
           center_x_num center_x_den real_num real_den
           dir_x_num dir_x_den n m)
        (ellipse_missed_out_x_den_Z
           center_x_den real_den dir_x_den n m)
        (ellipse_missed_out_y_num_Z
           center_y_num center_y_den real_num real_den
           dir_y_num dir_y_den n m)
        (ellipse_missed_out_y_den_Z
           center_y_den real_den dir_y_den n m) ”&&
    rat_poly_store_value_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"out" .ₛ"x"))
      (ellipse_missed_out_num_deg_Z n m)
      (ellipse_missed_out_den_deg_Z n m)
      (ellipse_missed_out_x_num_Z
         center_x_num center_x_den real_num real_den
         dir_x_num dir_x_den n m)
      (ellipse_missed_out_x_den_Z
         center_x_den real_den dir_x_den n m) **
    rat_poly_store_value_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"out" .ₛ"y"))
      (ellipse_missed_out_num_deg_Z n m)
      (ellipse_missed_out_den_deg_Z n m)
      (ellipse_missed_out_y_num_Z
         center_y_num center_y_den real_num real_den
         dir_y_num dir_y_den n m)
      (ellipse_missed_out_y_den_Z
         center_y_den real_den dir_y_den n m) **
    rat_poly_store_value_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"real_x"))
      (ellipse_missed_real_num_deg_Z n m)
      (ellipse_missed_real_den_deg_Z n m)
      (ellipse_missed_real_x_num_Z real_num dir_x_num n)
      (ellipse_missed_real_x_den_Z real_den dir_x_den m) **
    rat_poly_store_value_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"real_y"))
      (ellipse_missed_real_num_deg_Z n m)
      (ellipse_missed_real_den_deg_Z n m)
      (ellipse_missed_real_y_num_Z real_num dir_y_num n)
      (ellipse_missed_real_y_den_Z real_den dir_y_den m) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"op_real_x")) **
    rat_poly_binary_workspace_core_store_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"op_real_y")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"op_out_x")) **
    rat_poly_binary_workspace_tmp_store_exists_Z
      (&(ws # "rat_center_conic_missed_point_workspace" ->ₛ"op_out_y")) **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"center" .ₛ"x"))
      n m center_x_num center_x_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"center" .ₛ"y"))
      n m center_y_num center_y_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"real_scale"))
      n m real_num real_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"imag_scale"))
      n m imag_num imag_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"dir_x"))
      n m dir_x_num dir_x_den **
    rat_poly_store_value_exists_Z
      (&(e # "rat_ellipse" ->ₛ"dir_y"))
      n m dir_y_num dir_y_den **
    rat_poly_store_value_exists_Z zero n m zero_num zero_den.

Definition rat_ellipse_param_after_mul_two_t_tail_Z
  (ws : addr) (n m : Z) : Assertion :=
  rat_point_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out"))
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m)
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_y"))
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_y"))
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "x_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "y_shift"))
    (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_t2")) **
  rat_poly_binary_workspace_tmp_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_one_plus_t2")) **
  rat_poly_binary_workspace_tmp_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_one_minus_t2")) **
  rat_poly_binary_workspace_core_store_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_two_t")) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_x_shift"))
    (rat_poly_general_num_deg_Z
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_x"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_ellipse_addsub_tmp_len_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)) **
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
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)).

Definition rat_ellipse_param_y_tail_Z
  (ws : addr) (n m : Z) : Assertion :=
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "out" .ₛ "y"))
    (ellipse_out_num_deg_Z n m) (ellipse_out_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "real_y"))
    (ellipse_real_coord_num_deg_Z n m) (ellipse_real_coord_den_deg_Z n m) **
  rat_poly_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "imag_y"))
    (ellipse_imag_coord_num_deg_Z n m) (ellipse_imag_coord_den_deg_Z n m) **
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
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m))
    (rat_poly_general_den_deg_Z
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       (ellipse_real_coord_num_deg_Z n m)
       (ellipse_real_coord_den_deg_Z n m)
       (ellipse_imag_coord_num_deg_Z n m)
       (ellipse_imag_coord_den_deg_Z n m)) **
  rat_poly_binary_workspace_tmp_undef_exists_Z
    (&(ws # "rat_ellipse_param_workspace" ->ₛ "op_out_y"))
    (rat_poly_general_num_deg_Z n (ellipse_shift_num_deg_Z n m))
    (rat_poly_general_den_deg_Z m (ellipse_shift_den_deg_Z n m))
    (rat_poly_add_general_num_deg_Z
       n m (ellipse_shift_num_deg_Z n m) (ellipse_shift_den_deg_Z n m)).
