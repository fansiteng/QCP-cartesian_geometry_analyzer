Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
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

Module Type rat_geo_Strategy_Correct.

  Axiom rat_geo_strategy3_correctness : rat_geo_strategy3.
  Axiom rat_geo_strategy4_correctness : rat_geo_strategy4.
  Axiom rat_geo_strategy7_correctness : rat_geo_strategy7.
  Axiom rat_geo_strategy8_correctness : rat_geo_strategy8.
  Axiom rat_geo_strategy11_correctness : rat_geo_strategy11.
  Axiom rat_geo_strategy12_correctness : rat_geo_strategy12.
  Axiom rat_geo_strategy13_correctness : rat_geo_strategy13.
  Axiom rat_geo_strategy1_correctness : rat_geo_strategy1.
  Axiom rat_geo_strategy2_correctness : rat_geo_strategy2.
  Axiom rat_geo_strategy5_correctness : rat_geo_strategy5.
  Axiom rat_geo_strategy6_correctness : rat_geo_strategy6.
  Axiom rat_geo_strategy9_correctness : rat_geo_strategy9.
  Axiom rat_geo_strategy10_correctness : rat_geo_strategy10.

End rat_geo_Strategy_Correct.
