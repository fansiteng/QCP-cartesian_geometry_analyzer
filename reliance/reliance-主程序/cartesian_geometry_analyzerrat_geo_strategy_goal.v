Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.angle_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_intersection_frame_lib.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition rat_geo_strategy3 :=
  forall (x_num_ptr : Z) (x_num_deg : Z) (x_num : (@list Z)) (x_den : (@list Z)) (x_den_deg : Z) (x_den_ptr : Z) (p : Z) (y_den_ptr : Z) (y_den_deg : Z) (y_den : (@list Z)) (y_num : (@list Z)) (y_num_deg : Z) (y_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_point" ->ₛ "x") x_num_ptr x_den_ptr x_num_deg x_den_deg x_num x_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_point" ->ₛ "y") y_num_ptr y_den_ptr y_num_deg y_den_deg y_num y_den))
    |--
    (
    TT &&
    emp **
    ((rat_point_store_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr x_num_deg x_den_deg y_num_deg y_den_deg x_num x_den y_num y_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy4 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (p : Z) (x_den_ptr : Z) (y_den_ptr : Z) (x_den_deg : Z) (y_den_deg : Z) (x_den : (@list Z)) (y_den : (@list Z)) (y_num : (@list Z)) (x_num : (@list Z)) (y_num_deg : Z) (x_num_deg : Z) (y_num_ptr : Z) (x_num_ptr : Z),
    TT &&
    emp **
    ((rat_point_store_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr x_num_deg x_den_deg y_num_deg y_den_deg x_num x_den y_num y_den)) -*
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_point" ->ₛ "x") x_num_ptr x_den_ptr x_num_deg x_den_deg x_num x_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_point" ->ₛ "y") y_num_ptr y_den_ptr y_num_deg y_den_deg y_num y_den))
    ).

Definition rat_geo_strategy7 :=
  forall (x_num_ptr : Z) (old_x_num_deg : Z) (x_num_cap : Z) (x_den_cap : Z) (old_x_den_deg : Z) (x_den_ptr : Z) (p : Z) (y_den_ptr : Z) (old_y_den_deg : Z) (y_den_cap : Z) (y_num_cap : Z) (old_y_num_deg : Z) (y_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_point" ->ₛ "x") x_num_ptr x_den_ptr old_x_num_deg old_x_den_deg x_num_cap x_den_cap)) **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_point" ->ₛ "y") y_num_ptr y_den_ptr old_y_num_deg old_y_den_deg y_num_cap y_den_cap))
    |--
    (
    TT &&
    emp **
    ((rat_point_store_undef_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg x_num_cap x_den_cap y_num_cap y_den_cap))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy8 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (p : Z) (x_den_ptr : Z) (y_den_ptr : Z) (old_x_den_deg : Z) (old_y_den_deg : Z) (x_den_cap : Z) (y_den_cap : Z) (y_num_cap : Z) (x_num_cap : Z) (old_y_num_deg : Z) (old_x_num_deg : Z) (y_num_ptr : Z) (x_num_ptr : Z),
    TT &&
    emp **
    ((rat_point_store_undef_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg x_num_cap x_den_cap y_num_cap y_den_cap)) -*
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_point" ->ₛ "x") x_num_ptr x_den_ptr old_x_num_deg old_x_den_deg x_num_cap x_den_cap)) **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_point" ->ₛ "y") y_num_ptr y_den_ptr old_y_num_deg old_y_den_deg y_num_cap y_den_cap))
    ).

Definition rat_geo_strategy11 :=
  forall (b_num_ptr : Z) (b_num : (@list Z)) (b_den : (@list Z)) (b_den_ptr : Z) (a_den_ptr : Z) (a_den : (@list Z)) (a_num : (@list Z)) (a_num_ptr : Z) (p : Z) (c_den_ptr : Z) (m : Z) (c_den : (@list Z)) (c_num : (@list Z)) (n : Z) (c_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "A") a_num_ptr a_den_ptr n m a_num a_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "B") b_num_ptr b_den_ptr n m b_num b_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "C") c_num_ptr c_den_ptr n m c_num c_den))
    |--
    (
    TT &&
    emp **
    ((rat_line_store_Z p a_num_ptr a_den_ptr b_num_ptr b_den_ptr c_num_ptr c_den_ptr n m a_num a_den b_num b_den c_num c_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy12 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (p : Z) (a_den_ptr : Z) (b_den_ptr : Z) (c_den_ptr : Z) (m : Z) (a_den : (@list Z)) (b_den : (@list Z)) (c_den : (@list Z)) (c_num : (@list Z)) (b_num : (@list Z)) (a_num : (@list Z)) (n : Z) (c_num_ptr : Z) (b_num_ptr : Z) (a_num_ptr : Z),
    TT &&
    emp **
    ((rat_line_store_Z p a_num_ptr a_den_ptr b_num_ptr b_den_ptr c_num_ptr c_den_ptr n m a_num a_den b_num b_den c_num c_den)) -*
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "A") a_num_ptr a_den_ptr n m a_num a_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "B") b_num_ptr b_den_ptr n m b_num b_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "C") c_num_ptr c_den_ptr n m c_num c_den))
    ).

Definition rat_geo_strategy16 :=
  forall (det_num_ptr : Z) (det_num_deg : Z) (det_num : (@list Z)) (det_den : (@list Z)) (det_den_deg : Z) (det_den_ptr : Z) (p : Z) (dot_den_ptr : Z) (dot_den_deg : Z) (dot_den : (@list Z)) (dot_num : (@list Z)) (dot_num_deg : Z) (dot_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_angle" ->ₛ "det") det_num_ptr det_den_ptr det_num_deg det_den_deg det_num det_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_angle" ->ₛ "dot") dot_num_ptr dot_den_ptr dot_num_deg dot_den_deg dot_num dot_den))
    |--
    (
    TT &&
    emp **
    ((rat_angle_store_Z p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr det_num_deg det_den_deg dot_num_deg dot_den_deg det_num det_den dot_num dot_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy17 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (p : Z) (det_den_ptr : Z) (dot_den_ptr : Z) (det_den_deg : Z) (dot_den_deg : Z) (det_den : (@list Z)) (dot_den : (@list Z)) (dot_num : (@list Z)) (det_num : (@list Z)) (dot_num_deg : Z) (det_num_deg : Z) (dot_num_ptr : Z) (det_num_ptr : Z),
    TT &&
    emp **
    ((rat_angle_store_Z p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr det_num_deg det_den_deg dot_num_deg dot_den_deg det_num det_den dot_num dot_den)) -*
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_angle" ->ₛ "det") det_num_ptr det_den_ptr det_num_deg det_den_deg det_num det_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_angle" ->ₛ "dot") dot_num_ptr dot_den_ptr dot_num_deg dot_den_deg dot_num dot_den))
    ).

Definition rat_geo_strategy20 :=
  forall (det_num_ptr : Z) (old_det_num_deg : Z) (det_num_cap : Z) (det_den_cap : Z) (old_det_den_deg : Z) (det_den_ptr : Z) (p : Z) (dot_den_ptr : Z) (old_dot_den_deg : Z) (dot_den_cap : Z) (dot_num_cap : Z) (old_dot_num_deg : Z) (dot_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_angle" ->ₛ "det") det_num_ptr det_den_ptr old_det_num_deg old_det_den_deg det_num_cap det_den_cap)) **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_angle" ->ₛ "dot") dot_num_ptr dot_den_ptr old_dot_num_deg old_dot_den_deg dot_num_cap dot_den_cap))
    |--
    (
    TT &&
    emp **
    ((rat_angle_store_undef_Z p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr old_det_num_deg old_det_den_deg old_dot_num_deg old_dot_den_deg det_num_cap det_den_cap dot_num_cap dot_den_cap))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy21 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (p : Z) (det_den_ptr : Z) (dot_den_ptr : Z) (old_det_den_deg : Z) (old_dot_den_deg : Z) (det_den_cap : Z) (dot_den_cap : Z) (dot_num_cap : Z) (det_num_cap : Z) (old_dot_num_deg : Z) (old_det_num_deg : Z) (dot_num_ptr : Z) (det_num_ptr : Z),
    TT &&
    emp **
    ((rat_angle_store_undef_Z p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr old_det_num_deg old_det_den_deg old_dot_num_deg old_dot_den_deg det_num_cap det_den_cap dot_num_cap dot_den_cap)) -*
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_angle" ->ₛ "det") det_num_ptr det_den_ptr old_det_num_deg old_det_den_deg det_num_cap det_den_cap)) **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_angle" ->ₛ "dot") dot_num_ptr dot_den_ptr old_dot_num_deg old_dot_den_deg dot_num_cap dot_den_cap))
    ).

Definition rat_geo_strategy24 :=
  forall (sub_tmp1 : Z) (out_dot_den : Z) (old_out_dot_den_deg : Z) (out_den_cap : Z) (out_num_cap : Z) (old_out_dot_num_deg : Z) (out_dot_num : Z) (ws : Z) (sub_tmp2 : Z) (arr_cap : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((&( ((ws)) # "rat_line_angle_workspace" ->ₛ "out"))) # "rat_angle" ->ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg out_num_cap out_den_cap)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp1") sub_tmp1)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp2") sub_tmp2)) **
    ((IntArray.undef_full sub_tmp1 arr_cap)) **
    ((IntArray.undef_full sub_tmp2 arr_cap))
    |--
    (
    TT &&
    emp **
    ((line_angle_tmpbuf_undef_Z ws 0 0 out_dot_num out_dot_den 0 0 old_out_dot_num_deg old_out_dot_den_deg sub_tmp1 sub_tmp2 out_num_cap out_den_cap arr_cap))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy25 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (ws : Z) (out_dot_den : Z) (old_out_dot_den_deg : Z) (sub_tmp2 : Z) (out_den_cap : Z) (arr_cap : Z) (out_num_cap : Z) (sub_tmp1 : Z) (old_out_dot_num_deg : Z) (out_dot_num : Z),
    TT &&
    emp **
    ((line_angle_tmpbuf_undef_Z ws 0 0 out_dot_num out_dot_den 0 0 old_out_dot_num_deg old_out_dot_den_deg sub_tmp1 sub_tmp2 out_num_cap out_den_cap arr_cap)) -*
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((&( ((ws)) # "rat_line_angle_workspace" ->ₛ "out"))) # "rat_angle" ->ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg out_num_cap out_den_cap)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp1") sub_tmp1)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp2") sub_tmp2)) **
    ((IntArray.undef_full sub_tmp1 arr_cap)) **
    ((IntArray.undef_full sub_tmp2 arr_cap))
    ).

Definition rat_geo_strategy13 :=
  forall (den_cap : Z) (den_deg : Z) (old_den_deg : Z) (old_num_deg : Z) (num_deg : Z) (num_cap : Z) (p : Z) (den_ptr : Z) (den : (@list Z)) (num : (@list Z)) (num_ptr : Z),
    TT &&
    (“ (old_num_deg = num_deg) ”) &&
    (“ (old_den_deg = den_deg) ”) &&
    (“ (num_cap = num_deg) ”) &&
    (“ (den_cap = den_deg) ”) &&
    emp **
    ((rat_poly_store_Z p num_ptr den_ptr num_deg den_deg num den))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_undef_Z p num_ptr den_ptr num_deg den_deg num_deg den_deg))
    ) ** (
    TT &&
    emp **
    ((rat_poly_store_undef_Z p num_ptr den_ptr old_num_deg old_den_deg num_cap den_cap)) -*
    TT &&
    emp **
    ((rat_poly_store_undef_Z p num_ptr den_ptr old_num_deg old_den_deg num_cap den_cap))
    ).

Definition rat_geo_strategy1 :=
  forall (p : Z) (x_den_ptr : Z) (y_den_ptr : Z) (x_den_deg : Z) (y_den_deg : Z) (x_den : (@list Z)) (y_den : (@list Z)) (y_num : (@list Z)) (x_num : (@list Z)) (y_num_deg : Z) (x_num_deg : Z) (y_num_ptr : Z) (x_num_ptr : Z),
    TT &&
    emp **
    ((rat_point_store_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr x_num_deg x_den_deg y_num_deg y_den_deg x_num x_den y_num y_den))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_point" ->ₛ "x") x_num_ptr x_den_ptr x_num_deg x_den_deg x_num x_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_point" ->ₛ "y") y_num_ptr y_den_ptr y_num_deg y_den_deg y_num y_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy2 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (x_num_ptr : Z) (x_num_deg : Z) (x_num : (@list Z)) (x_den : (@list Z)) (x_den_deg : Z) (x_den_ptr : Z) (p : Z) (y_den_ptr : Z) (y_den_deg : Z) (y_den : (@list Z)) (y_num : (@list Z)) (y_num_deg : Z) (y_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_point" ->ₛ "x") x_num_ptr x_den_ptr x_num_deg x_den_deg x_num x_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_point" ->ₛ "y") y_num_ptr y_den_ptr y_num_deg y_den_deg y_num y_den)) -*
    TT &&
    emp **
    ((rat_point_store_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr x_num_deg x_den_deg y_num_deg y_den_deg x_num x_den y_num y_den))
    ).

Definition rat_geo_strategy5 :=
  forall (p : Z) (x_den_ptr : Z) (y_den_ptr : Z) (old_x_den_deg : Z) (old_y_den_deg : Z) (x_den_cap : Z) (y_den_cap : Z) (y_num_cap : Z) (x_num_cap : Z) (old_y_num_deg : Z) (old_x_num_deg : Z) (y_num_ptr : Z) (x_num_ptr : Z),
    TT &&
    emp **
    ((rat_point_store_undef_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg x_num_cap x_den_cap y_num_cap y_den_cap))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_point" ->ₛ "x") x_num_ptr x_den_ptr old_x_num_deg old_x_den_deg x_num_cap x_den_cap)) **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_point" ->ₛ "y") y_num_ptr y_den_ptr old_y_num_deg old_y_den_deg y_num_cap y_den_cap))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy6 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (x_num_ptr : Z) (old_x_num_deg : Z) (x_num_cap : Z) (x_den_cap : Z) (old_x_den_deg : Z) (x_den_ptr : Z) (p : Z) (y_den_ptr : Z) (old_y_den_deg : Z) (y_den_cap : Z) (y_num_cap : Z) (old_y_num_deg : Z) (y_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_point" ->ₛ "x") x_num_ptr x_den_ptr old_x_num_deg old_x_den_deg x_num_cap x_den_cap)) **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_point" ->ₛ "y") y_num_ptr y_den_ptr old_y_num_deg old_y_den_deg y_num_cap y_den_cap)) -*
    TT &&
    emp **
    ((rat_point_store_undef_Z p x_num_ptr x_den_ptr y_num_ptr y_den_ptr old_x_num_deg old_x_den_deg old_y_num_deg old_y_den_deg x_num_cap x_den_cap y_num_cap y_den_cap))
    ).

Definition rat_geo_strategy9 :=
  forall (p : Z) (a_den_ptr : Z) (b_den_ptr : Z) (c_den_ptr : Z) (m : Z) (a_den : (@list Z)) (b_den : (@list Z)) (c_den : (@list Z)) (c_num : (@list Z)) (b_num : (@list Z)) (a_num : (@list Z)) (n : Z) (c_num_ptr : Z) (b_num_ptr : Z) (a_num_ptr : Z),
    TT &&
    emp **
    ((rat_line_store_Z p a_num_ptr a_den_ptr b_num_ptr b_den_ptr c_num_ptr c_den_ptr n m a_num a_den b_num b_den c_num c_den))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "A") a_num_ptr a_den_ptr n m a_num a_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "B") b_num_ptr b_den_ptr n m b_num b_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "C") c_num_ptr c_den_ptr n m c_num c_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy10 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (b_num_ptr : Z) (b_num : (@list Z)) (b_den : (@list Z)) (b_den_ptr : Z) (a_den_ptr : Z) (a_den : (@list Z)) (a_num : (@list Z)) (a_num_ptr : Z) (p : Z) (c_den_ptr : Z) (m : Z) (c_den : (@list Z)) (c_num : (@list Z)) (n : Z) (c_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "A") a_num_ptr a_den_ptr n m a_num a_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "B") b_num_ptr b_den_ptr n m b_num b_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_line" ->ₛ "C") c_num_ptr c_den_ptr n m c_num c_den)) -*
    TT &&
    emp **
    ((rat_line_store_Z p a_num_ptr a_den_ptr b_num_ptr b_den_ptr c_num_ptr c_den_ptr n m a_num a_den b_num b_den c_num c_den))
    ).

Definition rat_geo_strategy14 :=
  forall (p : Z) (det_den_ptr : Z) (dot_den_ptr : Z) (det_den_deg : Z) (dot_den_deg : Z) (det_den : (@list Z)) (dot_den : (@list Z)) (dot_num : (@list Z)) (det_num : (@list Z)) (dot_num_deg : Z) (det_num_deg : Z) (dot_num_ptr : Z) (det_num_ptr : Z),
    TT &&
    emp **
    ((rat_angle_store_Z p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr det_num_deg det_den_deg dot_num_deg dot_den_deg det_num det_den dot_num dot_den))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_angle" ->ₛ "det") det_num_ptr det_den_ptr det_num_deg det_den_deg det_num det_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_angle" ->ₛ "dot") dot_num_ptr dot_den_ptr dot_num_deg dot_den_deg dot_num dot_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy15 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (det_num_ptr : Z) (det_num_deg : Z) (det_num : (@list Z)) (det_den : (@list Z)) (det_den_deg : Z) (det_den_ptr : Z) (p : Z) (dot_den_ptr : Z) (dot_den_deg : Z) (dot_den : (@list Z)) (dot_num : (@list Z)) (dot_num_deg : Z) (dot_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_Z &( ((p)) # "rat_angle" ->ₛ "det") det_num_ptr det_den_ptr det_num_deg det_den_deg det_num det_den)) **
    ((rat_poly_store_Z &( ((p)) # "rat_angle" ->ₛ "dot") dot_num_ptr dot_den_ptr dot_num_deg dot_den_deg dot_num dot_den)) -*
    TT &&
    emp **
    ((rat_angle_store_Z p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr det_num_deg det_den_deg dot_num_deg dot_den_deg det_num det_den dot_num dot_den))
    ).

Definition rat_geo_strategy18 :=
  forall (p : Z) (det_den_ptr : Z) (dot_den_ptr : Z) (old_det_den_deg : Z) (old_dot_den_deg : Z) (det_den_cap : Z) (dot_den_cap : Z) (dot_num_cap : Z) (det_num_cap : Z) (old_dot_num_deg : Z) (old_det_num_deg : Z) (dot_num_ptr : Z) (det_num_ptr : Z),
    TT &&
    emp **
    ((rat_angle_store_undef_Z p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr old_det_num_deg old_det_den_deg old_dot_num_deg old_dot_den_deg det_num_cap det_den_cap dot_num_cap dot_den_cap))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_angle" ->ₛ "det") det_num_ptr det_den_ptr old_det_num_deg old_det_den_deg det_num_cap det_den_cap)) **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_angle" ->ₛ "dot") dot_num_ptr dot_den_ptr old_dot_num_deg old_dot_den_deg dot_num_cap dot_den_cap))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy19 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (det_num_ptr : Z) (old_det_num_deg : Z) (det_num_cap : Z) (det_den_cap : Z) (old_det_den_deg : Z) (det_den_ptr : Z) (p : Z) (dot_den_ptr : Z) (old_dot_den_deg : Z) (dot_den_cap : Z) (dot_num_cap : Z) (old_dot_num_deg : Z) (dot_num_ptr : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_angle" ->ₛ "det") det_num_ptr det_den_ptr old_det_num_deg old_det_den_deg det_num_cap det_den_cap)) **
    ((rat_poly_store_undef_Z &( ((p)) # "rat_angle" ->ₛ "dot") dot_num_ptr dot_den_ptr old_dot_num_deg old_dot_den_deg dot_num_cap dot_den_cap)) -*
    TT &&
    emp **
    ((rat_angle_store_undef_Z p det_num_ptr det_den_ptr dot_num_ptr dot_den_ptr old_det_num_deg old_det_den_deg old_dot_num_deg old_dot_den_deg det_num_cap det_den_cap dot_num_cap dot_den_cap))
    ).

Definition rat_geo_strategy22 :=
  forall (ws : Z) (out_det_den : Z) (out_dot_den : Z) (old_out_det_den_deg : Z) (old_out_dot_den_deg : Z) (sub_tmp2 : Z) (out_den_cap : Z) (arr_cap : Z) (out_num_cap : Z) (sub_tmp1 : Z) (old_out_dot_num_deg : Z) (old_out_det_num_deg : Z) (out_dot_num : Z) (out_det_num : Z),
    TT &&
    emp **
    ((line_angle_tmpbuf_undef_Z ws out_det_num out_det_den out_dot_num out_dot_den old_out_det_num_deg old_out_det_den_deg old_out_dot_num_deg old_out_dot_den_deg sub_tmp1 sub_tmp2 out_num_cap out_den_cap arr_cap))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((&( ((ws)) # "rat_line_angle_workspace" ->ₛ "out"))) # "rat_angle" ->ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg out_num_cap out_den_cap)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp1") sub_tmp1)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp2") sub_tmp2)) **
    ((IntArray.undef_full sub_tmp1 arr_cap)) **
    ((IntArray.undef_full sub_tmp2 arr_cap))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy23 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (sub_tmp1 : Z) (out_det_num : Z) (old_out_det_num_deg : Z) (old_out_det_den_deg : Z) (out_det_den : Z) (out_dot_den : Z) (old_out_dot_den_deg : Z) (out_den_cap : Z) (out_num_cap : Z) (old_out_dot_num_deg : Z) (out_dot_num : Z) (ws : Z) (sub_tmp2 : Z) (arr_cap : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((&( ((ws)) # "rat_line_angle_workspace" ->ₛ "out"))) # "rat_angle" ->ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg out_num_cap out_den_cap)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp1") sub_tmp1)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp2") sub_tmp2)) **
    ((IntArray.undef_full sub_tmp1 arr_cap)) **
    ((IntArray.undef_full sub_tmp2 arr_cap)) -*
    TT &&
    emp **
    ((line_angle_tmpbuf_undef_Z ws out_det_num out_det_den out_dot_num out_dot_den old_out_det_num_deg old_out_det_den_deg old_out_dot_num_deg old_out_dot_den_deg sub_tmp1 sub_tmp2 out_num_cap out_den_cap arr_cap))
    ).

Definition rat_geo_strategy26 :=
  forall (ws : Z) (out_det_den : Z) (out_dot_den : Z) (old_out_det_den_deg : Z) (old_out_dot_den_deg : Z) (sub_tmp2 : Z) (out_den_cap : Z) (arr_cap : Z) (out_num_cap : Z) (sub_tmp1 : Z) (old_out_dot_num_deg : Z) (old_out_det_num_deg : Z) (out_dot_num : Z) (out_det_num : Z),
    TT &&
    emp **
    ((line_angle_tmpbuf_undef_Z ws out_det_num out_det_den out_dot_num out_dot_den old_out_det_num_deg old_out_det_den_deg old_out_dot_num_deg old_out_dot_den_deg sub_tmp1 sub_tmp2 out_num_cap out_den_cap arr_cap))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((&( ((ws)) # "rat_line_angle_workspace" ->ₛ "out"))) # "rat_angle" ->ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg out_num_cap out_den_cap)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp1") sub_tmp1)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp2") sub_tmp2)) **
    ((IntArray.undef_full sub_tmp1 arr_cap)) **
    ((IntArray.undef_full sub_tmp2 arr_cap))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy27 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (sub_tmp1 : Z) (out_det_num : Z) (old_out_det_num_deg : Z) (old_out_det_den_deg : Z) (out_det_den : Z) (out_dot_den : Z) (old_out_dot_den_deg : Z) (out_den_cap : Z) (out_num_cap : Z) (old_out_dot_num_deg : Z) (out_dot_num : Z) (ws : Z) (sub_tmp2 : Z) (arr_cap : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((&( ((ws)) # "rat_line_angle_workspace" ->ₛ "out"))) # "rat_angle" ->ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg out_num_cap out_den_cap)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp1") sub_tmp1)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_angle_workspace" ->ₛ "sub_tmp2") sub_tmp2)) **
    ((IntArray.undef_full sub_tmp1 arr_cap)) **
    ((IntArray.undef_full sub_tmp2 arr_cap)) -*
    TT &&
    emp **
    ((line_angle_tmpbuf_undef_Z ws out_det_num out_det_den out_dot_num out_dot_den old_out_det_num_deg old_out_det_den_deg old_out_dot_num_deg old_out_dot_den_deg sub_tmp1 sub_tmp2 out_num_cap out_den_cap arr_cap))
    ).

Definition rat_geo_strategy32 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (sub_tmp1 : Z) (tmp_y_pre_num : Z) (old_tmp_y_pre_num_deg : Z) (old_tmp_y_pre_den_deg : Z) (tmp_y_pre_den : Z) (out_x_num : Z) (out_y_num : Z) (old_out_x_num_deg : Z) (old_out_y_num_deg : Z) (old_out_y_den_deg : Z) (old_out_x_den_deg : Z) (out_y_den : Z) (out_x_den : Z) (l2 : Z) (a1_den_ptr : Z) (b1_den_ptr : Z) (c1_den_ptr : Z) (a2_den_ptr : Z) (b2_den_ptr : Z) (c2_den_ptr : Z) (a1_den : (@list Z)) (b1_den : (@list Z)) (c1_den : (@list Z)) (a2_den : (@list Z)) (b2_den : (@list Z)) (c2_den : (@list Z)) (c2_num : (@list Z)) (b2_num : (@list Z)) (a2_num : (@list Z)) (c1_num : (@list Z)) (b1_num : (@list Z)) (a1_num : (@list Z)) (c2_num_ptr : Z) (b2_num_ptr : Z) (a2_num_ptr : Z) (c1_num_ptr : Z) (b1_num_ptr : Z) (a1_num_ptr : Z) (l1 : Z) (tmp_x_pre_den : Z) (old_tmp_x_pre_den_deg : Z) (old_tmp_x_pre_num_deg : Z) (tmp_x_pre_num : Z) (tmp_det_den : Z) (old_tmp_det_den_deg : Z) (old_tmp_det_num_deg : Z) (tmp_det_num : Z) (ws : Z) (sub_tmp2 : Z) (m : Z) (n : Z),
    TT &&
    emp **
    ((rat_point_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (Z.sub (Z.add (Z.sub (Z.mul 2 n) 1) (Z.sub (Z.mul 2 m) 1)) 1) (Z.sub (Z.add (Z.sub (Z.mul 2 m) 1) (Z.sub (Z.mul 2 m) 1)) 1))) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "sub_tmp1") sub_tmp1)) **
    ((poly_store FET_ptr &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "sub_tmp2") sub_tmp2)) **
    ((IntArray.undef_full sub_tmp1 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) **
    ((IntArray.undef_full sub_tmp2 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) -*
    TT &&
    emp **
    ((line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num_ptr a1_den_ptr b1_num_ptr b1_den_ptr c1_num_ptr c1_den_ptr a2_num_ptr a2_den_ptr b2_num_ptr b2_den_ptr c2_num_ptr c2_den_ptr n m a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den))
    ).

Definition rat_geo_strategy34 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (out_x_num : Z) (out_y_num : Z) (old_out_x_num_deg : Z) (old_out_y_num_deg : Z) (old_out_y_den_deg : Z) (old_out_x_den_deg : Z) (out_y_den : Z) (out_x_den : Z) (l2 : Z) (tmp_y_pre_den : Z) (sub_tmp2 : Z) (old_tmp_y_pre_den_deg : Z) (a1_den_ptr : Z) (b1_den_ptr : Z) (c1_den_ptr : Z) (a2_den_ptr : Z) (b2_den_ptr : Z) (c2_den_ptr : Z) (a1_den : (@list Z)) (b1_den : (@list Z)) (c1_den : (@list Z)) (a2_den : (@list Z)) (b2_den : (@list Z)) (c2_den : (@list Z)) (c2_num : (@list Z)) (b2_num : (@list Z)) (a2_num : (@list Z)) (c1_num : (@list Z)) (b1_num : (@list Z)) (a1_num : (@list Z)) (c2_num_ptr : Z) (b2_num_ptr : Z) (a2_num_ptr : Z) (c1_num_ptr : Z) (b1_num_ptr : Z) (a1_num_ptr : Z) (old_tmp_y_pre_num_deg : Z) (sub_tmp1 : Z) (tmp_y_pre_num : Z) (l1 : Z) (ws : Z) (tmp_det_den : Z) (old_tmp_det_den_deg : Z) (m : Z) (n : Z) (old_tmp_det_num_deg : Z) (tmp_det_num : Z),
    TT &&
    emp **
    ((rat_point_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3))) -*
    TT &&
    emp **
    ((line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num_ptr a1_den_ptr b1_num_ptr b1_den_ptr c1_num_ptr c1_den_ptr a2_num_ptr a2_den_ptr b2_num_ptr b2_den_ptr c2_num_ptr c2_den_ptr n m a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den))
    ).

Definition rat_geo_strategy35 :=
  forall (ws : Z) (l2 : Z) (out_x_den : Z) (out_y_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (sub_tmp2 : Z) (old_out_x_den_deg : Z) (old_out_y_den_deg : Z) (old_tmp_y_pre_den_deg : Z) (old_tmp_det_den_deg : Z) (a1_den_ptr : Z) (b1_den_ptr : Z) (c1_den_ptr : Z) (a2_den_ptr : Z) (b2_den_ptr : Z) (c2_den_ptr : Z) (m : Z) (a1_den : (@list Z)) (b1_den : (@list Z)) (c1_den : (@list Z)) (a2_den : (@list Z)) (b2_den : (@list Z)) (c2_den : (@list Z)) (c2_num : (@list Z)) (b2_num : (@list Z)) (a2_num : (@list Z)) (c1_num : (@list Z)) (b1_num : (@list Z)) (a1_num : (@list Z)) (n : Z) (c2_num_ptr : Z) (b2_num_ptr : Z) (a2_num_ptr : Z) (c1_num_ptr : Z) (b1_num_ptr : Z) (a1_num_ptr : Z) (old_tmp_det_num_deg : Z) (old_tmp_y_pre_num_deg : Z) (old_out_y_num_deg : Z) (old_out_x_num_deg : Z) (sub_tmp1 : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (out_y_num : Z) (out_x_num : Z) (l1 : Z),
    TT &&
    emp **
    ((line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num_ptr a1_den_ptr b1_num_ptr b1_den_ptr c1_num_ptr c1_den_ptr a2_num_ptr a2_den_ptr b2_num_ptr b2_den_ptr c2_num_ptr c2_den_ptr n m a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den))
    |--
    (
    TT &&
    emp **
    ((rat_point_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (Z.sub (Z.add (Z.sub (Z.mul 2 n) 1) (Z.sub (Z.mul 2 m) 1)) 1) (Z.sub (Z.add (Z.sub (Z.mul 2 m) 1) (Z.sub (Z.mul 2 m) 1)) 1)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy36 :=
  forall (ws : Z) (l2 : Z) (out_x_den : Z) (out_y_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (sub_tmp2 : Z) (old_out_x_den_deg : Z) (old_out_y_den_deg : Z) (old_tmp_y_pre_den_deg : Z) (old_tmp_det_den_deg : Z) (a1_den_ptr : Z) (b1_den_ptr : Z) (c1_den_ptr : Z) (a2_den_ptr : Z) (b2_den_ptr : Z) (c2_den_ptr : Z) (m : Z) (a1_den : (@list Z)) (b1_den : (@list Z)) (c1_den : (@list Z)) (a2_den : (@list Z)) (b2_den : (@list Z)) (c2_den : (@list Z)) (c2_num : (@list Z)) (b2_num : (@list Z)) (a2_num : (@list Z)) (c1_num : (@list Z)) (b1_num : (@list Z)) (a1_num : (@list Z)) (n : Z) (c2_num_ptr : Z) (b2_num_ptr : Z) (a2_num_ptr : Z) (c1_num_ptr : Z) (b1_num_ptr : Z) (a1_num_ptr : Z) (old_tmp_det_num_deg : Z) (old_tmp_y_pre_num_deg : Z) (old_out_y_num_deg : Z) (old_out_x_num_deg : Z) (sub_tmp1 : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (out_y_num : Z) (out_x_num : Z) (l1 : Z),
    TT &&
    emp **
    ((line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num_ptr a1_den_ptr b1_num_ptr b1_den_ptr c1_num_ptr c1_den_ptr a2_num_ptr a2_den_ptr b2_num_ptr b2_den_ptr c2_num_ptr c2_den_ptr n m a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den))
    |--
    (
    TT &&
    emp **
    ((rat_point_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (Z.sub (Z.add (Z.sub (Z.mul 2 n) 1) (Z.sub (Z.mul 2 m) 1)) 1) (Z.sub (Z.add (Z.sub (Z.mul 2 m) 1) (Z.sub (Z.mul 2 m) 1)) 1)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy37 :=
  forall (ws : Z) (l2 : Z) (out_x_den : Z) (out_y_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (sub_tmp2 : Z) (old_out_x_den_deg : Z) (old_out_y_den_deg : Z) (old_tmp_y_pre_den_deg : Z) (old_tmp_det_den_deg : Z) (a1_den_ptr : Z) (b1_den_ptr : Z) (c1_den_ptr : Z) (a2_den_ptr : Z) (b2_den_ptr : Z) (c2_den_ptr : Z) (m : Z) (a1_den : (@list Z)) (b1_den : (@list Z)) (c1_den : (@list Z)) (a2_den : (@list Z)) (b2_den : (@list Z)) (c2_den : (@list Z)) (c2_num : (@list Z)) (b2_num : (@list Z)) (a2_num : (@list Z)) (c1_num : (@list Z)) (b1_num : (@list Z)) (a1_num : (@list Z)) (n : Z) (c2_num_ptr : Z) (b2_num_ptr : Z) (a2_num_ptr : Z) (c1_num_ptr : Z) (b1_num_ptr : Z) (a1_num_ptr : Z) (old_tmp_det_num_deg : Z) (old_tmp_y_pre_num_deg : Z) (old_out_y_num_deg : Z) (old_out_x_num_deg : Z) (sub_tmp1 : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (out_y_num : Z) (out_x_num : Z) (l1 : Z),
    TT &&
    emp **
    ((line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num_ptr a1_den_ptr b1_num_ptr b1_den_ptr c1_num_ptr c1_den_ptr a2_num_ptr a2_den_ptr b2_num_ptr b2_den_ptr c2_num_ptr c2_den_ptr n m a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den))
    |--
    (
    TT &&
    emp **
    ((rat_point_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (Z.sub (Z.add (Z.sub (Z.mul 2 n) 1) (Z.sub (Z.mul 2 m) 1)) 1) (Z.sub (Z.add (Z.sub (Z.mul 2 m) 1) (Z.sub (Z.mul 2 m) 1)) 1)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy38 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (tmp_x_pre_num : Z) (x_num : (@list Z)) (x_den : (@list Z)) (tmp_x_pre_den : Z) (tmp_det_num : Z) (old_tmp_det_num_deg : Z) (old_tmp_det_den_deg : Z) (tmp_det_den : Z) (out_x_den : Z) (out_y_den : Z) (old_out_x_den_deg : Z) (old_out_y_den_deg : Z) (old_out_y_num_deg : Z) (old_out_x_num_deg : Z) (out_y_num : Z) (out_x_num : Z) (ws : Z) (tmp_y_pre_den : Z) (y_den : (@list Z)) (y_num : (@list Z)) (m : Z) (n : Z) (tmp_y_pre_num : Z),
    TT &&
    emp **
    ((rat_point_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) x_num x_den)) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) y_num y_den)) -*
    TT &&
    emp **
    ((line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m x_num x_den y_num y_den))
    ).

Definition rat_geo_strategy39 :=
  forall (ws : Z) (out_x_den : Z) (out_y_den : Z) (tmp_x_pre_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (old_out_x_den_deg : Z) (old_out_y_den_deg : Z) (old_tmp_det_den_deg : Z) (m : Z) (x_den : (@list Z)) (y_den : (@list Z)) (y_num : (@list Z)) (x_num : (@list Z)) (n : Z) (old_tmp_det_num_deg : Z) (old_out_y_num_deg : Z) (old_out_x_num_deg : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (tmp_x_pre_num : Z) (out_y_num : Z) (out_x_num : Z),
    TT &&
    emp **
    ((line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m x_num x_den y_num y_den))
    |--
    (
    TT &&
    emp **
    ((rat_point_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) x_num x_den)) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) y_num y_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy40 :=
  forall (ws : Z) (out_x_den : Z) (out_y_den : Z) (tmp_x_pre_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (old_out_x_den_deg : Z) (old_out_y_den_deg : Z) (old_tmp_det_den_deg : Z) (m : Z) (x_den : (@list Z)) (y_den : (@list Z)) (y_num : (@list Z)) (x_num : (@list Z)) (n : Z) (old_tmp_det_num_deg : Z) (old_out_y_num_deg : Z) (old_out_x_num_deg : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (tmp_x_pre_num : Z) (out_y_num : Z) (out_x_num : Z),
    TT &&
    emp **
    ((line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m x_num x_den y_num y_den))
    |--
    (
    TT &&
    emp **
    ((rat_point_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) x_num x_den)) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) y_num y_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy41 :=
  forall (ws : Z) (out_x_den : Z) (out_y_den : Z) (tmp_x_pre_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (old_out_x_den_deg : Z) (old_out_y_den_deg : Z) (old_tmp_det_den_deg : Z) (m : Z) (x_den : (@list Z)) (y_den : (@list Z)) (y_num : (@list Z)) (x_num : (@list Z)) (n : Z) (old_tmp_det_num_deg : Z) (old_out_y_num_deg : Z) (old_out_x_num_deg : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (tmp_x_pre_num : Z) (out_y_num : Z) (out_x_num : Z),
    TT &&
    emp **
    ((line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m x_num x_den y_num y_den))
    |--
    (
    TT &&
    emp **
    ((rat_point_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) x_num x_den)) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) y_num y_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy42 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (a1_num : Z) (b1_num : Z) (c1_num : Z) (la1_num : (@list Z)) (lb1_num : (@list Z)) (lc1_num : (@list Z)) (lc1_den : (@list Z)) (lb1_den : (@list Z)) (la1_den : (@list Z)) (c1_den : Z) (b1_den : Z) (a1_den : Z) (l1 : Z) (sub_tmp2 : Z) (tmp_mul2_num : Z) (tmp_mul2_den : Z) (out_y_num : Z) (old_out_y_num_deg : Z) (old_out_y_den_deg : Z) (out_y_den : Z) (out_x_den : Z) (tmp_x_pre_den : Z) (tmp_det_den : Z) (old_out_x_den_deg : Z) (x_pre_den : (@list Z)) (det_den : (@list Z)) (det_num : (@list Z)) (x_pre_num : (@list Z)) (old_out_x_num_deg : Z) (tmp_det_num : Z) (tmp_x_pre_num : Z) (out_x_num : Z) (tmp_mul1_den : Z) (tmp_mul1_num : Z) (sub_tmp1 : Z) (ws : Z) (tmp_y_pre_den : Z) (y_pre_den : (@list Z)) (y_pre_num : (@list Z)) (tmp_y_pre_num : Z) (l2 : Z) (a2_den : Z) (b2_den : Z) (c2_den : Z) (m : Z) (la2_den : (@list Z)) (lb2_den : (@list Z)) (lc2_den : (@list Z)) (lc2_num : (@list Z)) (lb2_num : (@list Z)) (la2_num : (@list Z)) (n : Z) (c2_num : Z) (b2_num : Z) (a2_num : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((&( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out"))) # "rat_point" ->ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1) (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1) (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1))) **
    ((IntArray.undef_full sub_tmp1 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) **
    ((IntArray.undef_full sub_tmp2 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) y_pre_num y_pre_den)) **
    ((rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den)) **
    ((rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den)) -*
    TT &&
    emp **
    ((line_intersection_before_xdiv_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m x_pre_num x_pre_den y_pre_num y_pre_den det_num det_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    ).

Definition rat_geo_strategy43 :=
  forall (ws : Z) (l2 : Z) (out_x_den : Z) (out_y_den : Z) (tmp_mul1_den : Z) (tmp_mul2_den : Z) (tmp_x_pre_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (sub_tmp2 : Z) (old_out_x_den_deg : Z) (old_out_y_den_deg : Z) (a1_den : Z) (b1_den : Z) (c1_den : Z) (a2_den : Z) (b2_den : Z) (c2_den : Z) (m : Z) (x_pre_den : (@list Z)) (y_pre_den : (@list Z)) (det_den : (@list Z)) (la1_den : (@list Z)) (lb1_den : (@list Z)) (lc1_den : (@list Z)) (la2_den : (@list Z)) (lb2_den : (@list Z)) (lc2_den : (@list Z)) (lc2_num : (@list Z)) (lb2_num : (@list Z)) (la2_num : (@list Z)) (lc1_num : (@list Z)) (lb1_num : (@list Z)) (la1_num : (@list Z)) (det_num : (@list Z)) (y_pre_num : (@list Z)) (x_pre_num : (@list Z)) (n : Z) (c2_num : Z) (b2_num : Z) (a2_num : Z) (c1_num : Z) (b1_num : Z) (a1_num : Z) (old_out_y_num_deg : Z) (old_out_x_num_deg : Z) (sub_tmp1 : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (tmp_x_pre_num : Z) (tmp_mul2_num : Z) (tmp_mul1_num : Z) (out_y_num : Z) (out_x_num : Z) (l1 : Z),
    TT &&
    emp **
    ((line_intersection_before_xdiv_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m x_pre_num x_pre_den y_pre_num y_pre_den det_num det_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_undef_Z &( ((&( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out"))) # "rat_point" ->ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1) (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1) (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1))) **
    ((IntArray.undef_full sub_tmp1 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) **
    ((IntArray.undef_full sub_tmp2 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) **
    ((rat_poly_store_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) y_pre_num y_pre_den)) **
    ((rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den)) **
    ((rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy44 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (a1_num : Z) (b1_num : Z) (c1_num : Z) (la1_num : (@list Z)) (lb1_num : (@list Z)) (lc1_num : (@list Z)) (lc1_den : (@list Z)) (lb1_den : (@list Z)) (la1_den : (@list Z)) (c1_den : Z) (b1_den : Z) (a1_den : Z) (l1 : Z) (sub_tmp1 : Z) (tmp_mul1_num : Z) (tmp_mul1_den : Z) (out_x_num : Z) (x_num : (@list Z)) (x_den : (@list Z)) (out_x_den : Z) (out_y_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (old_out_y_den_deg : Z) (y_pre_den : (@list Z)) (det_den : (@list Z)) (det_num : (@list Z)) (y_pre_num : (@list Z)) (old_out_y_num_deg : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (out_y_num : Z) (tmp_x_pre_den : Z) (tmp_x_pre_num : Z) (ws : Z) (tmp_mul2_den : Z) (tmp_mul2_num : Z) (sub_tmp2 : Z) (l2 : Z) (a2_den : Z) (b2_den : Z) (c2_den : Z) (m : Z) (la2_den : (@list Z)) (lb2_den : (@list Z)) (lc2_den : (@list Z)) (lc2_num : (@list Z)) (lb2_num : (@list Z)) (la2_num : (@list Z)) (n : Z) (c2_num : Z) (b2_num : Z) (a2_num : Z),
    TT &&
    emp **
    ((rat_poly_store_Z &( ((&( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out"))) # "rat_point" ->ₛ "x") out_x_num out_x_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) x_num x_den)) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1) (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1) (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1))) **
    ((IntArray.undef_full sub_tmp1 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) **
    ((IntArray.undef_full sub_tmp2 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) **
    ((rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den)) **
    ((rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den)) -*
    TT &&
    emp **
    ((line_intersection_before_ydiv_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m y_pre_num y_pre_den det_num det_den x_num x_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    ).

Definition rat_geo_strategy45 :=
  forall (ws : Z) (l2 : Z) (out_x_den : Z) (out_y_den : Z) (tmp_mul1_den : Z) (tmp_mul2_den : Z) (tmp_x_pre_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (sub_tmp2 : Z) (old_out_y_den_deg : Z) (a1_den : Z) (b1_den : Z) (c1_den : Z) (a2_den : Z) (b2_den : Z) (c2_den : Z) (m : Z) (y_pre_den : (@list Z)) (det_den : (@list Z)) (x_den : (@list Z)) (la1_den : (@list Z)) (lb1_den : (@list Z)) (lc1_den : (@list Z)) (la2_den : (@list Z)) (lb2_den : (@list Z)) (lc2_den : (@list Z)) (lc2_num : (@list Z)) (lb2_num : (@list Z)) (la2_num : (@list Z)) (lc1_num : (@list Z)) (lb1_num : (@list Z)) (la1_num : (@list Z)) (x_num : (@list Z)) (det_num : (@list Z)) (y_pre_num : (@list Z)) (n : Z) (c2_num : Z) (b2_num : Z) (a2_num : Z) (c1_num : Z) (b1_num : Z) (a1_num : Z) (old_out_y_num_deg : Z) (sub_tmp1 : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (tmp_x_pre_num : Z) (tmp_mul2_num : Z) (tmp_mul1_num : Z) (out_y_num : Z) (out_x_num : Z) (l1 : Z),
    TT &&
    emp **
    ((line_intersection_before_ydiv_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m y_pre_num y_pre_den det_num det_den x_num x_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_Z &( ((&( ((ws)) # "rat_line_intersection_workspace" ->ₛ "out"))) # "rat_point" ->ₛ "x") out_x_num out_x_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 6 m)) 7) x_num x_den)) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1) (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1))) **
    ((rat_poly_store_undef_Z &( ((ws)) # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1) (Z.sub (Z.add n n) 1) (Z.sub (Z.add m m) 1))) **
    ((IntArray.undef_full sub_tmp1 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) **
    ((IntArray.undef_full sub_tmp2 (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3))) **
    ((rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den)) **
    ((rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy46 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (tmp1 : Z) (a_num : Z) (la_num : (@list Z)) (la_den : (@list Z)) (a_den : Z) (a : Z) (out : Z) (out_den : Z) (old_out_den_deg : Z) (old_out_num_deg : Z) (out_num : Z) (b : Z) (b_den : Z) (lb_den : (@list Z)) (lb_num : (@list Z)) (b_num : Z) (tmp2 : Z) (m : Z) (n : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z out out_num out_den old_out_num_deg old_out_den_deg (Z.sub (Z.add n m) 1) (Z.sub (Z.add m m) 1))) **
    ((rat_poly_store_Z a a_num a_den n m la_num la_den)) **
    ((rat_poly_store_Z b b_num b_den n m lb_num lb_den)) **
    ((IntArray.undef_full tmp1 (Z.sub (Z.add n m) 1))) **
    ((IntArray.undef_full tmp2 (Z.sub (Z.add n m) 1))) -*
    TT &&
    emp **
    ((poly_frac_sub_call_frame_Z out tmp1 tmp2 a b out_num out_den a_num a_den b_num b_den old_out_num_deg old_out_den_deg n m la_num la_den lb_num lb_den))
    ).

Definition rat_geo_strategy47 :=
  forall (out : Z) (tmp2 : Z) (b : Z) (out_den : Z) (a_den : Z) (b_den : Z) (old_out_den_deg : Z) (m : Z) (la_den : (@list Z)) (lb_den : (@list Z)) (lb_num : (@list Z)) (la_num : (@list Z)) (n : Z) (old_out_num_deg : Z) (b_num : Z) (a_num : Z) (out_num : Z) (a : Z) (tmp1 : Z),
    TT &&
    emp **
    ((poly_frac_sub_call_frame_Z out tmp1 tmp2 a b out_num out_den a_num a_den b_num b_den old_out_num_deg old_out_den_deg n m la_num la_den lb_num lb_den))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_undef_Z out out_num out_den old_out_num_deg old_out_den_deg (Z.sub (Z.add n m) 1) (Z.sub (Z.add m m) 1))) **
    ((rat_poly_store_Z a a_num a_den n m la_num la_den)) **
    ((rat_poly_store_Z b b_num b_den n m lb_num lb_den)) **
    ((IntArray.undef_full tmp1 (Z.sub (Z.add n m) 1))) **
    ((IntArray.undef_full tmp2 (Z.sub (Z.add n m) 1)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy48 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (a_num : Z) (la_num : (@list Z)) (la_den : (@list Z)) (a_den : Z) (a : Z) (out : Z) (out_den : Z) (old_out_den_deg : Z) (old_out_num_deg : Z) (out_num : Z) (b : Z) (b_den : Z) (m : Z) (lb_den : (@list Z)) (lb_num : (@list Z)) (n : Z) (b_num : Z),
    TT &&
    emp **
    ((rat_poly_store_undef_Z out out_num out_den old_out_num_deg old_out_den_deg (Z.sub (Z.add n m) 1) (Z.sub (Z.add m n) 1))) **
    ((rat_poly_store_Z a a_num a_den n m la_num la_den)) **
    ((rat_poly_store_Z b b_num b_den n m lb_num lb_den)) -*
    TT &&
    emp **
    ((poly_frac_div_call_frame_Z out a b out_num out_den a_num a_den b_num b_den old_out_num_deg old_out_den_deg n m la_num la_den lb_num lb_den))
    ).

Definition rat_geo_strategy49 :=
  forall (out : Z) (b : Z) (out_den : Z) (a_den : Z) (b_den : Z) (old_out_den_deg : Z) (m : Z) (la_den : (@list Z)) (lb_den : (@list Z)) (lb_num : (@list Z)) (la_num : (@list Z)) (n : Z) (old_out_num_deg : Z) (b_num : Z) (a_num : Z) (out_num : Z) (a : Z),
    TT &&
    emp **
    ((poly_frac_div_call_frame_Z out a b out_num out_den a_num a_den b_num b_den old_out_num_deg old_out_den_deg n m la_num la_den lb_num lb_den))
    |--
    (
    TT &&
    emp **
    ((rat_poly_store_undef_Z out out_num out_den old_out_num_deg old_out_den_deg (Z.sub (Z.add n m) 1) (Z.sub (Z.add m n) 1))) **
    ((rat_poly_store_Z a a_num a_den n m la_num la_den)) **
    ((rat_poly_store_Z b b_num b_den n m lb_num lb_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy50 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (tmp_x_pre : Z) (tmp_det : Z) (out_x : Z) (ws : Z) (l2 : Z) (out_x_den : Z) (out_y_den : Z) (tmp_mul1_den : Z) (tmp_mul2_den : Z) (tmp_x_pre_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (sub_tmp2 : Z) (old_out_x_den_deg : Z) (old_out_y_den_deg : Z) (a1_den : Z) (b1_den : Z) (c1_den : Z) (a2_den : Z) (b2_den : Z) (c2_den : Z) (m : Z) (x_pre_den : (@list Z)) (y_pre_den : (@list Z)) (det_den : (@list Z)) (la1_den : (@list Z)) (lb1_den : (@list Z)) (lc1_den : (@list Z)) (la2_den : (@list Z)) (lb2_den : (@list Z)) (lc2_den : (@list Z)) (lc2_num : (@list Z)) (lb2_num : (@list Z)) (la2_num : (@list Z)) (lc1_num : (@list Z)) (lb1_num : (@list Z)) (la1_num : (@list Z)) (det_num : (@list Z)) (y_pre_num : (@list Z)) (x_pre_num : (@list Z)) (n : Z) (c2_num : Z) (b2_num : Z) (a2_num : Z) (c1_num : Z) (b1_num : Z) (a1_num : Z) (old_out_y_num_deg : Z) (old_out_x_num_deg : Z) (sub_tmp1 : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (tmp_x_pre_num : Z) (tmp_mul2_num : Z) (tmp_mul1_num : Z) (out_y_num : Z) (out_x_num : Z) (l1 : Z),
    TT &&
    emp **
    ((poly_frac_div_call_frame_Z out_x tmp_x_pre tmp_det out_x_num out_x_den tmp_x_pre_num tmp_x_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) x_pre_num x_pre_den det_num det_den)) **
    ((line_intersection_before_xdiv_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m x_pre_num x_pre_den y_pre_num y_pre_den det_num det_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den)) -*
    TT &&
    emp **
    ((line_intersection_xdiv_frame_Z out_x tmp_x_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m x_pre_num x_pre_den y_pre_num y_pre_den det_num det_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    ).

Definition rat_geo_strategy51 :=
  forall (out_x : Z) (tmp_det : Z) (l1 : Z) (out_x_num : Z) (out_y_num : Z) (tmp_mul1_num : Z) (tmp_mul2_num : Z) (tmp_x_pre_num : Z) (tmp_y_pre_num : Z) (tmp_det_num : Z) (sub_tmp1 : Z) (old_out_x_num_deg : Z) (old_out_y_num_deg : Z) (a1_num : Z) (b1_num : Z) (c1_num : Z) (a2_num : Z) (b2_num : Z) (c2_num : Z) (n : Z) (x_pre_num : (@list Z)) (y_pre_num : (@list Z)) (det_num : (@list Z)) (la1_num : (@list Z)) (lb1_num : (@list Z)) (lc1_num : (@list Z)) (la2_num : (@list Z)) (lb2_num : (@list Z)) (lc2_num : (@list Z)) (lc2_den : (@list Z)) (lb2_den : (@list Z)) (la2_den : (@list Z)) (lc1_den : (@list Z)) (lb1_den : (@list Z)) (la1_den : (@list Z)) (det_den : (@list Z)) (y_pre_den : (@list Z)) (x_pre_den : (@list Z)) (m : Z) (c2_den : Z) (b2_den : Z) (a2_den : Z) (c1_den : Z) (b1_den : Z) (a1_den : Z) (old_out_y_den_deg : Z) (old_out_x_den_deg : Z) (sub_tmp2 : Z) (tmp_det_den : Z) (tmp_y_pre_den : Z) (tmp_x_pre_den : Z) (tmp_mul2_den : Z) (tmp_mul1_den : Z) (out_y_den : Z) (out_x_den : Z) (l2 : Z) (ws : Z) (tmp_x_pre : Z),
    TT &&
    emp **
    ((line_intersection_xdiv_frame_Z out_x tmp_x_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m x_pre_num x_pre_den y_pre_num y_pre_den det_num det_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    |--
    (
    TT &&
    emp **
    ((poly_frac_div_call_frame_Z out_x tmp_x_pre tmp_det out_x_num out_x_den tmp_x_pre_num tmp_x_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) x_pre_num x_pre_den det_num det_den)) **
    ((line_intersection_before_xdiv_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m x_pre_num x_pre_den y_pre_num y_pre_den det_num det_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rat_geo_strategy52 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (tmp_y_pre : Z) (tmp_det : Z) (out_y : Z) (ws : Z) (l2 : Z) (out_x_den : Z) (out_y_den : Z) (tmp_mul1_den : Z) (tmp_mul2_den : Z) (tmp_x_pre_den : Z) (tmp_y_pre_den : Z) (tmp_det_den : Z) (sub_tmp2 : Z) (old_out_y_den_deg : Z) (a1_den : Z) (b1_den : Z) (c1_den : Z) (a2_den : Z) (b2_den : Z) (c2_den : Z) (m : Z) (y_pre_den : (@list Z)) (det_den : (@list Z)) (x_den : (@list Z)) (la1_den : (@list Z)) (lb1_den : (@list Z)) (lc1_den : (@list Z)) (la2_den : (@list Z)) (lb2_den : (@list Z)) (lc2_den : (@list Z)) (lc2_num : (@list Z)) (lb2_num : (@list Z)) (la2_num : (@list Z)) (lc1_num : (@list Z)) (lb1_num : (@list Z)) (la1_num : (@list Z)) (x_num : (@list Z)) (det_num : (@list Z)) (y_pre_num : (@list Z)) (n : Z) (c2_num : Z) (b2_num : Z) (a2_num : Z) (c1_num : Z) (b1_num : Z) (a1_num : Z) (old_out_y_num_deg : Z) (sub_tmp1 : Z) (tmp_det_num : Z) (tmp_y_pre_num : Z) (tmp_x_pre_num : Z) (tmp_mul2_num : Z) (tmp_mul1_num : Z) (out_y_num : Z) (out_x_num : Z) (l1 : Z),
    TT &&
    emp **
    ((poly_frac_div_call_frame_Z out_y tmp_y_pre tmp_det out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) y_pre_num y_pre_den det_num det_den)) **
    ((line_intersection_before_ydiv_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m y_pre_num y_pre_den det_num det_den x_num x_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den)) -*
    TT &&
    emp **
    ((line_intersection_ydiv_frame_Z out_y tmp_y_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m y_pre_num y_pre_den det_num det_den x_num x_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    ).

Definition rat_geo_strategy53 :=
  forall (out_y : Z) (tmp_det : Z) (l1 : Z) (out_x_num : Z) (out_y_num : Z) (tmp_mul1_num : Z) (tmp_mul2_num : Z) (tmp_x_pre_num : Z) (tmp_y_pre_num : Z) (tmp_det_num : Z) (sub_tmp1 : Z) (old_out_y_num_deg : Z) (a1_num : Z) (b1_num : Z) (c1_num : Z) (a2_num : Z) (b2_num : Z) (c2_num : Z) (n : Z) (y_pre_num : (@list Z)) (det_num : (@list Z)) (x_num : (@list Z)) (la1_num : (@list Z)) (lb1_num : (@list Z)) (lc1_num : (@list Z)) (la2_num : (@list Z)) (lb2_num : (@list Z)) (lc2_num : (@list Z)) (lc2_den : (@list Z)) (lb2_den : (@list Z)) (la2_den : (@list Z)) (lc1_den : (@list Z)) (lb1_den : (@list Z)) (la1_den : (@list Z)) (x_den : (@list Z)) (det_den : (@list Z)) (y_pre_den : (@list Z)) (m : Z) (c2_den : Z) (b2_den : Z) (a2_den : Z) (c1_den : Z) (b1_den : Z) (a1_den : Z) (old_out_y_den_deg : Z) (sub_tmp2 : Z) (tmp_det_den : Z) (tmp_y_pre_den : Z) (tmp_x_pre_den : Z) (tmp_mul2_den : Z) (tmp_mul1_den : Z) (out_y_den : Z) (out_x_den : Z) (l2 : Z) (ws : Z) (tmp_y_pre : Z),
    TT &&
    emp **
    ((line_intersection_ydiv_frame_Z out_y tmp_y_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m y_pre_num y_pre_den det_num det_den x_num x_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    |--
    (
    TT &&
    emp **
    ((poly_frac_div_call_frame_Z out_y tmp_y_pre tmp_det out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_y_num_deg old_out_y_den_deg (Z.sub (Z.add (Z.mul 2 n) (Z.mul 2 m)) 3) (Z.sub (Z.mul 4 m) 3) y_pre_num y_pre_den det_num det_den)) **
    ((line_intersection_before_ydiv_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den sub_tmp1 sub_tmp2 old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m y_pre_num y_pre_den det_num det_den x_num x_den la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type rat_geo_Strategy_Correct.

  Axiom rat_geo_strategy3_correctness : rat_geo_strategy3.
  Axiom rat_geo_strategy4_correctness : rat_geo_strategy4.
  Axiom rat_geo_strategy7_correctness : rat_geo_strategy7.
  Axiom rat_geo_strategy8_correctness : rat_geo_strategy8.
  Axiom rat_geo_strategy11_correctness : rat_geo_strategy11.
  Axiom rat_geo_strategy12_correctness : rat_geo_strategy12.
  Axiom rat_geo_strategy16_correctness : rat_geo_strategy16.
  Axiom rat_geo_strategy17_correctness : rat_geo_strategy17.
  Axiom rat_geo_strategy20_correctness : rat_geo_strategy20.
  Axiom rat_geo_strategy21_correctness : rat_geo_strategy21.
  Axiom rat_geo_strategy24_correctness : rat_geo_strategy24.
  Axiom rat_geo_strategy25_correctness : rat_geo_strategy25.
  Axiom rat_geo_strategy13_correctness : rat_geo_strategy13.
  Axiom rat_geo_strategy1_correctness : rat_geo_strategy1.
  Axiom rat_geo_strategy2_correctness : rat_geo_strategy2.
  Axiom rat_geo_strategy5_correctness : rat_geo_strategy5.
  Axiom rat_geo_strategy6_correctness : rat_geo_strategy6.
  Axiom rat_geo_strategy9_correctness : rat_geo_strategy9.
  Axiom rat_geo_strategy10_correctness : rat_geo_strategy10.
  Axiom rat_geo_strategy14_correctness : rat_geo_strategy14.
  Axiom rat_geo_strategy15_correctness : rat_geo_strategy15.
  Axiom rat_geo_strategy18_correctness : rat_geo_strategy18.
  Axiom rat_geo_strategy19_correctness : rat_geo_strategy19.
  Axiom rat_geo_strategy22_correctness : rat_geo_strategy22.
  Axiom rat_geo_strategy23_correctness : rat_geo_strategy23.
  Axiom rat_geo_strategy26_correctness : rat_geo_strategy26.
  Axiom rat_geo_strategy27_correctness : rat_geo_strategy27.
  Axiom rat_geo_strategy32_correctness : rat_geo_strategy32.
  Axiom rat_geo_strategy34_correctness : rat_geo_strategy34.
  Axiom rat_geo_strategy35_correctness : rat_geo_strategy35.
  Axiom rat_geo_strategy36_correctness : rat_geo_strategy36.
  Axiom rat_geo_strategy37_correctness : rat_geo_strategy37.
  Axiom rat_geo_strategy38_correctness : rat_geo_strategy38.
  Axiom rat_geo_strategy39_correctness : rat_geo_strategy39.
  Axiom rat_geo_strategy40_correctness : rat_geo_strategy40.
  Axiom rat_geo_strategy41_correctness : rat_geo_strategy41.
  Axiom rat_geo_strategy42_correctness : rat_geo_strategy42.
  Axiom rat_geo_strategy43_correctness : rat_geo_strategy43.
  Axiom rat_geo_strategy44_correctness : rat_geo_strategy44.
  Axiom rat_geo_strategy45_correctness : rat_geo_strategy45.
  Axiom rat_geo_strategy46_correctness : rat_geo_strategy46.
  Axiom rat_geo_strategy47_correctness : rat_geo_strategy47.
  Axiom rat_geo_strategy48_correctness : rat_geo_strategy48.
  Axiom rat_geo_strategy49_correctness : rat_geo_strategy49.
  Axiom rat_geo_strategy50_correctness : rat_geo_strategy50.
  Axiom rat_geo_strategy51_correctness : rat_geo_strategy51.
  Axiom rat_geo_strategy52_correctness : rat_geo_strategy52.
  Axiom rat_geo_strategy53_correctness : rat_geo_strategy53.

End rat_geo_Strategy_Correct.
