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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_abs_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_line_abs_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
Require Import rat_line_strategy_goal.
Require Import rat_line_strategy_proof.

(*----- Function rat_point_from_coords -----*)

Definition rat_point_from_coords_return_wit_1 := 
(
forall (y_pre: Z) (x_pre: Z) (out_pre: Z) (yv: rat_poly_val) (xv: rat_poly_val) (PreH1 : (rat_poly_copy_spec_R yv (rat_poly_copy_val_Z (yv)) )) (PreH2 : (rat_poly_copy_spec_R xv (rat_poly_copy_val_Z (xv)) )) ,
  (rat_poly_store_Z y_pre yv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "y") (rat_poly_copy_val_Z (yv)) )
  **  (rat_poly_store_Z x_pre xv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_copy_val_Z (xv)) )
|--
  EX (rv: rat_point_val) ,
  “ (rat_point_from_coords_spec_Z xv yv rv ) ”
  &&  (rat_poly_store_Z x_pre xv )
  **  (rat_poly_store_Z y_pre yv )
  **  (rat_point_store_Z out_pre rv )
) \/
(
forall (y_pre: Z) (x_pre: Z) (out_pre: Z) (yv: rat_poly_val) (xv: rat_poly_val) (PreH1 : (rat_poly_copy_spec_R yv (rat_poly_copy_val_Z (yv)) )) (PreH2 : (rat_poly_copy_spec_R xv (rat_poly_copy_val_Z (xv)) )) ,
  (rat_poly_store_Z y_pre yv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "y") (rat_poly_copy_val_Z (yv)) )
  **  (rat_poly_store_Z x_pre xv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_copy_val_Z (xv)) )
|--
  EX (rv: rat_point_val) ,
  “ (rat_point_from_coords_spec_Z xv yv rv ) ”
  &&  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "y") (rpt_y (rv)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x (rv)) )
  **  (rat_poly_store_Z x_pre xv )
  **  (rat_poly_store_Z y_pre yv )
).

Definition rat_point_from_coords_partial_solve_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (out_pre: Z) (yv: rat_poly_val) (xv: rat_poly_val) ,
  (rat_poly_store_Z x_pre xv )
  **  (rat_poly_store_Z y_pre yv )
  **  (rat_point_store_undef_Z out_pre )
|--
  (rat_poly_store_Z x_pre xv )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "x") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z y_pre yv )
.

Definition rat_point_from_coords_partial_solve_wit_2 := 
forall (y_pre: Z) (x_pre: Z) (out_pre: Z) (yv: rat_poly_val) (xv: rat_poly_val) (PreH1 : (rat_poly_copy_spec_R xv (rat_poly_copy_val_Z (xv)) )) ,
  (rat_poly_store_Z x_pre xv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_copy_val_Z (xv)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z y_pre yv )
|--
  “ (rat_poly_copy_spec_R xv (rat_poly_copy_val_Z (xv)) ) ”
  &&  (rat_poly_store_Z y_pre yv )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z x_pre xv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_copy_val_Z (xv)) )
.

(*----- Function rat_line_from_coeffs -----*)

Definition rat_line_from_coeffs_return_wit_1 := 
(
forall (C_pre: Z) (B_pre: Z) (A_pre: Z) (out_pre: Z) (Cv: rat_poly_val) (Bv: rat_poly_val) (Av: rat_poly_val) (PreH1 : (rat_poly_copy_spec_R Cv (rat_poly_copy_val_Z (Cv)) )) (PreH2 : (rat_poly_copy_spec_R Bv (rat_poly_copy_val_Z (Bv)) )) (PreH3 : (rat_poly_copy_spec_R Av (rat_poly_copy_val_Z (Av)) )) ,
  (rat_poly_store_Z C_pre Cv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "C") (rat_poly_copy_val_Z (Cv)) )
  **  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (Bv)) )
  **  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (Av)) )
|--
  EX (rv: rat_line_val) ,
  “ (rat_line_from_coeffs_spec_Z Av Bv Cv rv ) ”
  &&  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_Z C_pre Cv )
  **  (rat_line_store_Z out_pre rv )
) \/
(
forall (C_pre: Z) (B_pre: Z) (A_pre: Z) (out_pre: Z) (Cv: rat_poly_val) (Bv: rat_poly_val) (Av: rat_poly_val) (PreH1 : (rat_poly_copy_spec_R Cv (rat_poly_copy_val_Z (Cv)) )) (PreH2 : (rat_poly_copy_spec_R Bv (rat_poly_copy_val_Z (Bv)) )) (PreH3 : (rat_poly_copy_spec_R Av (rat_poly_copy_val_Z (Av)) )) ,
  (rat_poly_store_Z C_pre Cv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "C") (rat_poly_copy_val_Z (Cv)) )
  **  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (Bv)) )
  **  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (Av)) )
|--
  EX (rv: rat_line_val) ,
  “ (rat_line_from_coeffs_spec_Z Av Bv Cv rv ) ”
  &&  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "C") (rlv_C (rv)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rlv_B (rv)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rlv_A (rv)) )
  **  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_Z C_pre Cv )
).

Definition rat_line_from_coeffs_partial_solve_wit_1 := 
forall (C_pre: Z) (B_pre: Z) (A_pre: Z) (out_pre: Z) (Cv: rat_poly_val) (Bv: rat_poly_val) (Av: rat_poly_val) ,
  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_Z C_pre Cv )
  **  (rat_line_store_undef_Z out_pre )
|--
  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "A") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_Z C_pre Cv )
.

Definition rat_line_from_coeffs_partial_solve_wit_2 := 
forall (C_pre: Z) (B_pre: Z) (A_pre: Z) (out_pre: Z) (Cv: rat_poly_val) (Bv: rat_poly_val) (Av: rat_poly_val) (PreH1 : (rat_poly_copy_spec_R Av (rat_poly_copy_val_Z (Av)) )) ,
  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (Av)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_Z C_pre Cv )
|--
  “ (rat_poly_copy_spec_R Av (rat_poly_copy_val_Z (Av)) ) ”
  &&  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (Av)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_Z C_pre Cv )
.

Definition rat_line_from_coeffs_partial_solve_wit_3 := 
forall (C_pre: Z) (B_pre: Z) (A_pre: Z) (out_pre: Z) (Cv: rat_poly_val) (Bv: rat_poly_val) (Av: rat_poly_val) (PreH1 : (rat_poly_copy_spec_R Bv (rat_poly_copy_val_Z (Bv)) )) (PreH2 : (rat_poly_copy_spec_R Av (rat_poly_copy_val_Z (Av)) )) ,
  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (Bv)) )
  **  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (Av)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_Z C_pre Cv )
|--
  “ (rat_poly_copy_spec_R Bv (rat_poly_copy_val_Z (Bv)) ) ” 
  &&  “ (rat_poly_copy_spec_R Av (rat_poly_copy_val_Z (Av)) ) ”
  &&  (rat_poly_store_Z C_pre Cv )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_Z B_pre Bv )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (Bv)) )
  **  (rat_poly_store_Z A_pre Av )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (Av)) )
.

(*----- Function rat_line_from_points -----*)

Definition rat_line_from_points_entail_wit_1 := 
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rpt_x (p2v)) (rpt_y (p1v)) (rat_poly_mul_val_Z ((rpt_x (p2v))) ((rpt_y (p1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rpt_x (p1v)) (rpt_y (p2v)) (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )) (PreH3 : (rat_poly_sub_spec_R (rpt_x (p2v)) (rpt_x (p1v)) (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )) (PreH4 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH5 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_poly_mul_val_Z ((rpt_x (p2v))) ((rpt_y (p1v)))) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
|--
  “ (rat_line_from_points_guard_Z p1v p2v ) ”
  &&  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_line_from_points_A_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_line_from_points_B_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
) \/
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rpt_x (p2v)) (rpt_y (p1v)) (rat_poly_mul_val_Z ((rpt_x (p2v))) ((rpt_y (p1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rpt_x (p1v)) (rpt_y (p2v)) (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )) (PreH3 : (rat_poly_sub_spec_R (rpt_x (p2v)) (rpt_x (p1v)) (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )) (PreH4 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH5 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_poly_mul_val_Z ((rpt_x (p2v))) ((rpt_y (p1v)))) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
|--
  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_line_from_points_A_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_line_from_points_B_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
).

Definition rat_line_from_points_entail_wit_1_split_goal_spatial := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rpt_x (p2v)) (rpt_y (p1v)) (rat_poly_mul_val_Z ((rpt_x (p2v))) ((rpt_y (p1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rpt_x (p1v)) (rpt_y (p2v)) (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )) (PreH3 : (rat_poly_sub_spec_R (rpt_x (p2v)) (rpt_x (p1v)) (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )) (PreH4 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH5 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_poly_mul_val_Z ((rpt_x (p2v))) ((rpt_y (p1v)))) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
|--
  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_line_from_points_A_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_line_from_points_B_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
.

Definition rat_line_from_points_return_wit_1 := 
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_from_points_c_left_val_Z (p1v) (p2v)) (rat_line_from_points_c_right_val_Z (p1v) (p2v)) (rat_poly_sub_val_Z ((rat_line_from_points_c_left_val_Z (p1v) (p2v))) ((rat_line_from_points_c_right_val_Z (p1v) (p2v)))) )) (PreH2 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "C") (rat_poly_sub_val_Z ((rat_line_from_points_c_left_val_Z (p1v) (p2v))) ((rat_line_from_points_c_right_val_Z (p1v) (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_line_from_points_A_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_line_from_points_B_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
|--
  EX (rv: rat_line_val) ,
  “ (rat_line_from_points_spec_Z p1v p2v rv ) ”
  &&  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_line_from_points_workspace_result_Z ws_pre p1v p2v )
) \/
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_from_points_c_left_val_Z (p1v) (p2v)) (rat_line_from_points_c_right_val_Z (p1v) (p2v)) (rat_poly_sub_val_Z ((rat_line_from_points_c_left_val_Z (p1v) (p2v))) ((rat_line_from_points_c_right_val_Z (p1v) (p2v)))) )) (PreH2 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "C") (rat_poly_sub_val_Z ((rat_line_from_points_c_left_val_Z (p1v) (p2v))) ((rat_line_from_points_c_right_val_Z (p1v) (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_line_from_points_A_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_line_from_points_B_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
|--
  EX (rv: rat_line_val) ,
  “ (rat_line_from_points_spec_Z p1v p2v rv ) ”
  &&  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "C") (rlv_C (rv)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rlv_B (rv)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rlv_A (rv)) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_line_from_points_workspace_result_Z ws_pre p1v p2v )
).

Definition rat_line_from_points_partial_solve_wit_1_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_line_from_points_guard_Z p1v p2v )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_from_points_workspace_undef_Z ws_pre )
|--
  “ (rat_poly_sub_guard_Z (rpt_y (p1v)) (rpt_y (p2v)) ) ”
.

Definition rat_line_from_points_partial_solve_wit_1_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_from_points_workspace_undef_Z ws_pre )
|--
  “ (rat_poly_sub_guard_Z (rpt_y (p1v)) (rpt_y (p2v)) ) ” 
  &&  “ (rat_line_from_points_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "A") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
.

Definition rat_line_from_points_partial_solve_wit_1 := rat_line_from_points_partial_solve_wit_1_pure -> rat_line_from_points_partial_solve_wit_1_aux.

Definition rat_line_from_points_partial_solve_wit_2_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH2 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
|--
  “ (rat_poly_sub_guard_Z (rpt_x (p2v)) (rpt_x (p1v)) ) ”
.

Definition rat_line_from_points_partial_solve_wit_2_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH2 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
|--
  “ (rat_poly_sub_guard_Z (rpt_x (p2v)) (rpt_x (p1v)) ) ” 
  &&  “ (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) ) ” 
  &&  “ (rat_line_from_points_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
.

Definition rat_line_from_points_partial_solve_wit_2 := rat_line_from_points_partial_solve_wit_2_pure -> rat_line_from_points_partial_solve_wit_2_aux.

Definition rat_line_from_points_partial_solve_wit_3_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_x (p2v)) (rpt_x (p1v)) (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )) (PreH2 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH3 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
|--
  “ (rat_poly_mul_guard_Z (rpt_x (p1v)) (rpt_y (p2v)) ) ”
.

Definition rat_line_from_points_partial_solve_wit_3_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_x (p2v)) (rpt_x (p1v)) (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )) (PreH2 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH3 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
|--
  “ (rat_poly_mul_guard_Z (rpt_x (p1v)) (rpt_y (p2v)) ) ” 
  &&  “ (rat_poly_sub_spec_R (rpt_x (p2v)) (rpt_x (p1v)) (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) ) ” 
  &&  “ (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) ) ” 
  &&  “ (rat_line_from_points_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
.

Definition rat_line_from_points_partial_solve_wit_3 := rat_line_from_points_partial_solve_wit_3_pure -> rat_line_from_points_partial_solve_wit_3_aux.

Definition rat_line_from_points_partial_solve_wit_4_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rpt_x (p1v)) (rpt_y (p2v)) (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )) (PreH2 : (rat_poly_sub_spec_R (rpt_x (p2v)) (rpt_x (p1v)) (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )) (PreH3 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH4 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
|--
  “ (rat_poly_mul_guard_Z (rpt_x (p2v)) (rpt_y (p1v)) ) ”
.

Definition rat_line_from_points_partial_solve_wit_4_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rpt_x (p1v)) (rpt_y (p2v)) (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )) (PreH2 : (rat_poly_sub_spec_R (rpt_x (p2v)) (rpt_x (p1v)) (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )) (PreH3 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH4 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
|--
  “ (rat_poly_mul_guard_Z (rpt_x (p2v)) (rpt_y (p1v)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rpt_x (p1v)) (rpt_y (p2v)) (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) ) ” 
  &&  “ (rat_poly_sub_spec_R (rpt_x (p2v)) (rpt_x (p1v)) (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) ) ” 
  &&  “ (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) ) ” 
  &&  “ (rat_line_from_points_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_poly_mul_val_Z ((rpt_x (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_sub_val_Z ((rpt_x (p2v))) ((rpt_x (p1v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
.

Definition rat_line_from_points_partial_solve_wit_4 := rat_line_from_points_partial_solve_wit_4_pure -> rat_line_from_points_partial_solve_wit_4_aux.

Definition rat_line_from_points_partial_solve_wit_5_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_line_from_points_guard_Z p1v p2v )) ,
  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_line_from_points_A_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_line_from_points_B_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
|--
  “ (rat_poly_sub_guard_Z (rat_line_from_points_c_left_val_Z (p1v) (p2v)) (rat_line_from_points_c_right_val_Z (p1v) (p2v)) ) ”
.

Definition rat_line_from_points_partial_solve_wit_5_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_line_from_points_guard_Z p1v p2v )) ,
  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_line_from_points_A_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_line_from_points_B_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
|--
  “ (rat_poly_sub_guard_Z (rat_line_from_points_c_left_val_Z (p1v) (p2v)) (rat_line_from_points_c_right_val_Z (p1v) (p2v)) ) ” 
  &&  “ (rat_line_from_points_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_left") (rat_line_from_points_c_left_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "c_right") (rat_line_from_points_c_right_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "C_ws") )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_line_from_points_A_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "A_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_line_from_points_B_val_Z (p1v) (p2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_from_points_workspace" ->ₛ "B_ws") (rpt_x (p2v)) (rpt_x (p1v)) )
.

Definition rat_line_from_points_partial_solve_wit_5 := rat_line_from_points_partial_solve_wit_5_pure -> rat_line_from_points_partial_solve_wit_5_aux.

(*----- Function rat_line_from_point_slope_raw -----*)

Definition rat_line_from_point_slope_raw_entail_wit_1 := 
(
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R slopev (rpt_x (pv)) (rat_poly_mul_val_Z (slopev) ((rpt_x (pv)))) )) (PreH2 : (rat_poly_copy_spec_R minus_onev (rat_poly_copy_val_Z (minus_onev)) )) (PreH3 : (rat_poly_copy_spec_R slopev (rat_poly_copy_val_Z (slopev)) )) (PreH4 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_poly_mul_val_Z (slopev) ((rpt_x (pv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
|--
  “ (rat_line_point_slope_raw_guard_Z pv slopev minus_onev ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
) \/
(
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R slopev (rpt_x (pv)) (rat_poly_mul_val_Z (slopev) ((rpt_x (pv)))) )) (PreH2 : (rat_poly_copy_spec_R minus_onev (rat_poly_copy_val_Z (minus_onev)) )) (PreH3 : (rat_poly_copy_spec_R slopev (rat_poly_copy_val_Z (slopev)) )) (PreH4 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_poly_mul_val_Z (slopev) ((rpt_x (pv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
|--
  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
).

Definition rat_line_from_point_slope_raw_entail_wit_1_split_goal_spatial := 
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R slopev (rpt_x (pv)) (rat_poly_mul_val_Z (slopev) ((rpt_x (pv)))) )) (PreH2 : (rat_poly_copy_spec_R minus_onev (rat_poly_copy_val_Z (minus_onev)) )) (PreH3 : (rat_poly_copy_spec_R slopev (rat_poly_copy_val_Z (slopev)) )) (PreH4 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_poly_mul_val_Z (slopev) ((rpt_x (pv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
|--
  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
.

Definition rat_line_from_point_slope_raw_return_wit_1 := 
(
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_y (pv)) (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) (rat_poly_sub_val_Z ((rpt_y (pv))) ((rat_line_point_slope_raw_kx_val_Z (pv) (slopev)))) )) (PreH2 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "C") (rat_poly_sub_val_Z ((rpt_y (pv))) ((rat_line_point_slope_raw_kx_val_Z (pv) (slopev)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") (rpt_y (pv)) (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
|--
  EX (rv: rat_line_val) ,
  “ (rat_line_point_slope_raw_spec_Z pv slopev minus_onev rv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_line_point_slope_raw_workspace_store_Z ws_pre pv slopev )
) \/
(
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_y (pv)) (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) (rat_poly_sub_val_Z ((rpt_y (pv))) ((rat_line_point_slope_raw_kx_val_Z (pv) (slopev)))) )) (PreH2 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "C") (rat_poly_sub_val_Z ((rpt_y (pv))) ((rat_line_point_slope_raw_kx_val_Z (pv) (slopev)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") (rpt_y (pv)) (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
|--
  EX (rv: rat_line_val) ,
  “ (rat_line_point_slope_raw_spec_Z pv slopev minus_onev rv ) ”
  &&  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "C") (rlv_C (rv)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rlv_B (rv)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rlv_A (rv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_line_point_slope_raw_workspace_store_Z ws_pre pv slopev )
).

Definition rat_line_from_point_slope_raw_partial_solve_wit_1 := 
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_point_slope_raw_workspace_Z ws_pre pv slopev )
|--
  “ (rat_line_point_slope_raw_guard_Z pv slopev minus_onev ) ”
  &&  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "A") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_line_point_slope_raw_workspace_Z ws_pre pv slopev )
.

Definition rat_line_from_point_slope_raw_partial_solve_wit_2 := 
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_poly_copy_spec_R slopev (rat_poly_copy_val_Z (slopev)) )) (PreH2 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_line_point_slope_raw_workspace_Z ws_pre pv slopev )
|--
  “ (rat_poly_copy_spec_R slopev (rat_poly_copy_val_Z (slopev)) ) ” 
  &&  “ (rat_line_point_slope_raw_guard_Z pv slopev minus_onev ) ”
  &&  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "B") )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_point_slope_raw_workspace_Z ws_pre pv slopev )
.

Definition rat_line_from_point_slope_raw_partial_solve_wit_3_pure := 
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_poly_copy_spec_R minus_onev (rat_poly_copy_val_Z (minus_onev)) )) (PreH2 : (rat_poly_copy_spec_R slopev (rat_poly_copy_val_Z (slopev)) )) (PreH3 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "slope" ) )) # Ptr  |-> slope_pre)
  **  ((( &( "minus_one" ) )) # Ptr  |-> minus_one_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_point_slope_raw_workspace_Z ws_pre pv slopev )
|--
  “ (rat_poly_mul_guard_Z slopev (rpt_x (pv)) ) ”
.

Definition rat_line_from_point_slope_raw_partial_solve_wit_3_aux := 
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_poly_copy_spec_R minus_onev (rat_poly_copy_val_Z (minus_onev)) )) (PreH2 : (rat_poly_copy_spec_R slopev (rat_poly_copy_val_Z (slopev)) )) (PreH3 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_point_slope_raw_workspace_Z ws_pre pv slopev )
|--
  “ (rat_poly_mul_guard_Z slopev (rpt_x (pv)) ) ” 
  &&  “ (rat_poly_copy_spec_R minus_onev (rat_poly_copy_val_Z (minus_onev)) ) ” 
  &&  “ (rat_poly_copy_spec_R slopev (rat_poly_copy_val_Z (slopev)) ) ” 
  &&  “ (rat_line_point_slope_raw_guard_Z pv slopev minus_onev ) ”
  &&  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
.

Definition rat_line_from_point_slope_raw_partial_solve_wit_3 := rat_line_from_point_slope_raw_partial_solve_wit_3_pure -> rat_line_from_point_slope_raw_partial_solve_wit_3_aux.

Definition rat_line_from_point_slope_raw_partial_solve_wit_4_pure := 
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "slope" ) )) # Ptr  |-> slope_pre)
  **  ((( &( "minus_one" ) )) # Ptr  |-> minus_one_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
|--
  “ (rat_poly_sub_guard_Z (rpt_y (pv)) (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) ) ”
.

Definition rat_line_from_point_slope_raw_partial_solve_wit_4_aux := 
forall (minus_one_pre: Z) (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (minus_onev: rat_poly_val) (slopev: rat_poly_val) (pv: rat_point_val) (PreH1 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
|--
  “ (rat_poly_sub_guard_Z (rpt_y (pv)) (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) ) ” 
  &&  “ (rat_line_point_slope_raw_guard_Z pv slopev minus_onev ) ”
  &&  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "kx") (rat_line_point_slope_raw_kx_val_Z (pv) (slopev)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_line" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_point_slope_raw_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z minus_one_pre minus_onev )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "A") (rat_poly_copy_val_Z (slopev)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_line" ->ₛ "B") (rat_poly_copy_val_Z (minus_onev)) )
.

Definition rat_line_from_point_slope_raw_partial_solve_wit_4 := rat_line_from_point_slope_raw_partial_solve_wit_4_pure -> rat_line_from_point_slope_raw_partial_solve_wit_4_aux.

(*----- Function rat_line_from_point_slope -----*)

Definition rat_line_from_point_slope_entail_wit_1 := 
(
forall (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (slopev: rat_poly_val) (pv: rat_point_val) (minus_onev: rat_poly_val) (rv_2: rat_line_val) (PreH1 : (rat_line_point_slope_raw_spec_Z pv slopev minus_onev rv_2 )) (PreH2 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_workspace" ->ₛ "minus_one") minus_onev )
  **  (rat_line_store_Z out_pre rv_2 )
  **  (rat_line_point_slope_raw_workspace_store_Z &((ws_pre)  # "rat_line_point_slope_workspace" ->ₛ "raw_ws") pv slopev )
|--
  EX (rv: rat_line_val) ,
  “ (rat_line_point_slope_spec_Z pv slopev rv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_line_point_slope_workspace_store_Z ws_pre pv slopev )
) \/
(
forall (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (slopev: rat_poly_val) (pv: rat_point_val) (minus_onev: rat_poly_val) (rv_2: rat_line_val) (PreH1 : (rat_line_point_slope_raw_spec_Z pv slopev minus_onev rv_2 )) (PreH2 : (rat_line_point_slope_raw_guard_Z pv slopev minus_onev )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_workspace" ->ₛ "minus_one") minus_onev )
  **  (rat_line_store_Z out_pre rv_2 )
  **  (rat_line_point_slope_raw_workspace_store_Z &((ws_pre)  # "rat_line_point_slope_workspace" ->ₛ "raw_ws") pv slopev )
|--
  EX (rv: rat_line_val) ,
  “ (rat_line_point_slope_spec_Z pv slopev rv ) ”
  &&  (rat_line_point_slope_raw_workspace_store_Z &((ws_pre)  # "rat_line_point_slope_workspace" ->ₛ "raw_ws") pv slopev )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_workspace" ->ₛ "minus_one") minus_onev )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_line_store_Z out_pre rv )
).

Definition rat_line_from_point_slope_return_wit_1 := 
forall (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (slopev: rat_poly_val) (pv: rat_point_val) (rv_2: rat_line_val) (PreH1 : (rat_line_point_slope_spec_Z pv slopev rv_2 )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_line_store_Z out_pre rv_2 )
  **  (rat_line_point_slope_workspace_store_Z ws_pre pv slopev )
|--
  EX (rv: rat_line_val) ,
  “ (rat_line_point_slope_spec_Z pv slopev rv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_line_point_slope_workspace_store_Z ws_pre pv slopev )
.

Definition rat_line_from_point_slope_partial_solve_wit_1_pure := 
forall (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (slopev: rat_poly_val) (pv: rat_point_val) (minus_onev: rat_poly_val) (PreH1 : (rat_line_point_slope_guard_Z pv slopev )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "slope" ) )) # Ptr  |-> slope_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_point_slope_workspace_Z ws_pre pv slopev )
|--
  “ (rat_line_point_slope_raw_guard_Z pv slopev minus_onev ) ”
.

Definition rat_line_from_point_slope_partial_solve_wit_1_aux := 
forall (slope_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (slopev: rat_poly_val) (pv: rat_point_val) (minus_onev: rat_poly_val) (PreH1 : (rat_line_point_slope_guard_Z pv slopev )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_point_slope_workspace_Z ws_pre pv slopev )
|--
  “ (rat_line_point_slope_raw_guard_Z pv slopev minus_onev ) ” 
  &&  “ (rat_line_point_slope_raw_guard_Z pv slopev minus_onev ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z slope_pre slopev )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_point_slope_workspace" ->ₛ "minus_one") minus_onev )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_point_slope_raw_workspace_Z &((ws_pre)  # "rat_line_point_slope_workspace" ->ₛ "raw_ws") pv slopev )
.

Definition rat_line_from_point_slope_partial_solve_wit_1 := rat_line_from_point_slope_partial_solve_wit_1_pure -> rat_line_from_point_slope_partial_solve_wit_1_aux.

(*----- Function rat_line_intersection -----*)

Definition rat_line_intersection_entail_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l2v)) (rlv_B (l1v)) (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH3 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l2v)) (rlv_B (l1v)) (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH3 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_point_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
).

Definition rat_line_intersection_entail_wit_1_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l2v)) (rlv_B (l1v)) (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH3 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_point_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
.

Definition rat_line_intersection_entail_wit_2 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (l2v)) (rlv_C (l1v)) (rat_poly_mul_val_Z ((rlv_B (l2v))) ((rlv_C (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_B (l1v)) (rlv_C (l2v)) (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )) (PreH3 : (rat_poly_sub_spec_R (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_poly_mul_val_Z ((rlv_B (l2v))) ((rlv_C (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (l2v)) (rlv_C (l1v)) (rat_poly_mul_val_Z ((rlv_B (l2v))) ((rlv_C (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_B (l1v)) (rlv_C (l2v)) (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )) (PreH3 : (rat_poly_sub_spec_R (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_poly_mul_val_Z ((rlv_B (l2v))) ((rlv_C (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
).

Definition rat_line_intersection_entail_wit_2_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (l2v)) (rlv_C (l1v)) (rat_poly_mul_val_Z ((rlv_B (l2v))) ((rlv_C (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_B (l1v)) (rlv_C (l2v)) (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )) (PreH3 : (rat_poly_sub_spec_R (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_poly_mul_val_Z ((rlv_B (l2v))) ((rlv_C (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
.

Definition rat_line_intersection_entail_wit_3 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_intersection_x_left_val_Z (l1v) (l2v)) (rat_line_intersection_x_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_x_left_val_Z (l1v) (l2v))) ((rat_line_intersection_x_right_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_poly_sub_val_Z ((rat_line_intersection_x_left_val_Z (l1v) (l2v))) ((rat_line_intersection_x_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "x") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_intersection_x_left_val_Z (l1v) (l2v)) (rat_line_intersection_x_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_x_left_val_Z (l1v) (l2v))) ((rat_line_intersection_x_right_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "x") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_poly_sub_val_Z ((rat_line_intersection_x_left_val_Z (l1v) (l2v))) ((rat_line_intersection_x_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "x") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
).

Definition rat_line_intersection_entail_wit_3_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_intersection_x_left_val_Z (l1v) (l2v)) (rat_line_intersection_x_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_x_left_val_Z (l1v) (l2v))) ((rat_line_intersection_x_right_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "x") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_poly_sub_val_Z ((rat_line_intersection_x_left_val_Z (l1v) (l2v))) ((rat_line_intersection_x_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "x") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
.

Definition rat_line_intersection_entail_wit_4 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l2v)) (rlv_A (l1v)) (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH3 : (rat_poly_div_spec_R (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
|--
  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l2v)) (rlv_A (l1v)) (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH3 : (rat_poly_div_spec_R (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
).

Definition rat_line_intersection_entail_wit_4_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l2v)) (rlv_A (l1v)) (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH3 : (rat_poly_div_spec_R (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
.

Definition rat_line_intersection_entail_wit_5 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_intersection_y_left_val_Z (l1v) (l2v)) (rat_line_intersection_y_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_y_left_val_Z (l1v) (l2v))) ((rat_line_intersection_y_right_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_poly_sub_val_Z ((rat_line_intersection_y_left_val_Z (l1v) (l2v))) ((rat_line_intersection_y_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
|--
  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_line_intersection_y_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_intersection_y_left_val_Z (l1v) (l2v)) (rat_line_intersection_y_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_y_left_val_Z (l1v) (l2v))) ((rat_line_intersection_y_right_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_poly_sub_val_Z ((rat_line_intersection_y_left_val_Z (l1v) (l2v))) ((rat_line_intersection_y_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_line_intersection_y_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
).

Definition rat_line_intersection_entail_wit_5_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_intersection_y_left_val_Z (l1v) (l2v)) (rat_line_intersection_y_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_y_left_val_Z (l1v) (l2v))) ((rat_line_intersection_y_right_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_poly_sub_val_Z ((rat_line_intersection_y_left_val_Z (l1v) (l2v))) ((rat_line_intersection_y_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_line_intersection_y_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
.

Definition rat_line_intersection_return_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_div_spec_R (rat_line_intersection_y_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_y_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_line_intersection_y_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "y") (rat_poly_div_val_Z ((rat_line_intersection_y_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
|--
  EX (rv: rat_point_val) ,
  “ (rat_line_intersection_spec_R l1v l2v rv ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_point_store_Z out_pre rv )
  **  (rat_line_intersection_workspace_store_Z ws_pre l1v l2v )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_div_spec_R (rat_line_intersection_y_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_y_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_line_intersection_y_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "y") (rat_poly_div_val_Z ((rat_line_intersection_y_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
|--
  EX (rv: rat_point_val) ,
  “ (rat_line_intersection_spec_R l1v l2v rv ) ”
  &&  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "y") (rpt_y (rv)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x (rv)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_line_intersection_workspace_store_Z ws_pre l1v l2v )
).

Definition rat_line_intersection_partial_solve_wit_1_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_point_store_undef_Z out_pre )
  **  (rat_line_intersection_workspace_Z ws_pre l1v l2v )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l1v)) (rlv_B (l2v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_1_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_point_store_undef_Z out_pre )
  **  (rat_line_intersection_workspace_Z ws_pre l1v l2v )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l1v)) (rlv_B (l2v)) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_point_store_undef_Z out_pre )
.

Definition rat_line_intersection_partial_solve_wit_1 := rat_line_intersection_partial_solve_wit_1_pure -> rat_line_intersection_partial_solve_wit_1_aux.

Definition rat_line_intersection_partial_solve_wit_2_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l2v)) (rlv_B (l1v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_2_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l2v)) (rlv_B (l1v)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_point_store_undef_Z out_pre )
.

Definition rat_line_intersection_partial_solve_wit_2 := rat_line_intersection_partial_solve_wit_2_pure -> rat_line_intersection_partial_solve_wit_2_aux.

Definition rat_line_intersection_partial_solve_wit_3_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_3_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
.

Definition rat_line_intersection_partial_solve_wit_3 := rat_line_intersection_partial_solve_wit_3_pure -> rat_line_intersection_partial_solve_wit_3_aux.

Definition rat_line_intersection_partial_solve_wit_4_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (l1v)) (rlv_C (l2v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_4_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (l1v)) (rlv_C (l2v)) ) ” 
  &&  “ (rat_poly_sub_spec_R (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
.

Definition rat_line_intersection_partial_solve_wit_4 := rat_line_intersection_partial_solve_wit_4_pure -> rat_line_intersection_partial_solve_wit_4_aux.

Definition rat_line_intersection_partial_solve_wit_5_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (l1v)) (rlv_C (l2v)) (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )) (PreH2 : (rat_poly_sub_spec_R (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (l2v)) (rlv_C (l1v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_5_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (l1v)) (rlv_C (l2v)) (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )) (PreH2 : (rat_poly_sub_spec_R (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (l2v)) (rlv_C (l1v)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_B (l1v)) (rlv_C (l2v)) (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) ) ” 
  &&  “ (rat_poly_sub_spec_R (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_C (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_poly_sub_val_Z ((rat_line_intersection_det_left_val_Z (l1v) (l2v))) ((rat_line_intersection_det_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
.

Definition rat_line_intersection_partial_solve_wit_5 := rat_line_intersection_partial_solve_wit_5_pure -> rat_line_intersection_partial_solve_wit_5_aux.

Definition rat_line_intersection_partial_solve_wit_6_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rat_line_intersection_x_left_val_Z (l1v) (l2v)) (rat_line_intersection_x_right_val_Z (l1v) (l2v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_6_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rat_line_intersection_x_left_val_Z (l1v) (l2v)) (rat_line_intersection_x_right_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_point_store_undef_Z out_pre )
.

Definition rat_line_intersection_partial_solve_wit_6 := rat_line_intersection_partial_solve_wit_6_pure -> rat_line_intersection_partial_solve_wit_6_aux.

Definition rat_line_intersection_partial_solve_wit_7_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "x") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
|--
  “ (rat_poly_div_guard_Z (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_7_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "x") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
|--
  “ (rat_poly_div_guard_Z (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "x") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
.

Definition rat_line_intersection_partial_solve_wit_7 := rat_line_intersection_partial_solve_wit_7_pure -> rat_line_intersection_partial_solve_wit_7_aux.

Definition rat_line_intersection_partial_solve_wit_8_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_div_spec_R (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l1v)) (rlv_A (l2v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_8_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_div_spec_R (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l1v)) (rlv_A (l2v)) ) ” 
  &&  “ (rat_poly_div_spec_R (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
.

Definition rat_line_intersection_partial_solve_wit_8 := rat_line_intersection_partial_solve_wit_8_pure -> rat_line_intersection_partial_solve_wit_8_aux.

Definition rat_line_intersection_partial_solve_wit_9_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH2 : (rat_poly_div_spec_R (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l2v)) (rlv_A (l1v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_9_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH2 : (rat_poly_div_spec_R (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l2v)) (rlv_A (l1v)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) ) ” 
  &&  “ (rat_poly_div_spec_R (rat_line_intersection_x_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rat_poly_div_val_Z ((rat_line_intersection_x_num_val_Z (l1v) (l2v))) ((rat_line_intersection_det_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
.

Definition rat_line_intersection_partial_solve_wit_9 := rat_line_intersection_partial_solve_wit_9_pure -> rat_line_intersection_partial_solve_wit_9_aux.

Definition rat_line_intersection_partial_solve_wit_10_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
|--
  “ (rat_poly_sub_guard_Z (rat_line_intersection_y_left_val_Z (l1v) (l2v)) (rat_line_intersection_y_right_val_Z (l1v) (l2v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_10_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
|--
  “ (rat_poly_sub_guard_Z (rat_line_intersection_y_left_val_Z (l1v) (l2v)) (rat_line_intersection_y_right_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
.

Definition rat_line_intersection_partial_solve_wit_10 := rat_line_intersection_partial_solve_wit_10_pure -> rat_line_intersection_partial_solve_wit_10_aux.

Definition rat_line_intersection_partial_solve_wit_11_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_line_intersection_y_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
|--
  “ (rat_poly_div_guard_Z (rat_line_intersection_y_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) ) ”
.

Definition rat_line_intersection_partial_solve_wit_11_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_line_intersection_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_line_intersection_y_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
|--
  “ (rat_poly_div_guard_Z (rat_line_intersection_y_num_val_Z (l1v) (l2v)) (rat_line_intersection_det_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_line_intersection_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_num") (rat_line_intersection_y_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det") (rat_line_intersection_det_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((out_pre)  # "rat_point" ->ₛ "y") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((out_pre)  # "rat_point" ->ₛ "x") (rpt_x ((rat_line_intersection_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_left") (rat_line_intersection_det_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_right") (rat_line_intersection_det_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "det_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_left") (rat_line_intersection_x_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_right") (rat_line_intersection_x_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_num") (rat_line_intersection_x_num_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "x_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_left") (rat_line_intersection_y_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_right") (rat_line_intersection_y_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "y_ws") )
.

Definition rat_line_intersection_partial_solve_wit_11 := rat_line_intersection_partial_solve_wit_11_pure -> rat_line_intersection_partial_solve_wit_11_aux.

(*----- Function rat_point_distance2 -----*)

Definition rat_point_distance2_entail_wit_1 := 
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH2 : (rat_poly_sub_spec_R (rpt_x (p1v)) (rpt_x (p2v)) (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )) (PreH3 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") (rpt_x (p1v)) (rpt_x (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_point_distance2_guard_Z p1v p2v ) ”
  &&  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH2 : (rat_poly_sub_spec_R (rpt_x (p1v)) (rpt_x (p2v)) (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )) (PreH3 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") (rpt_x (p1v)) (rpt_x (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_point_distance2_entail_wit_1_split_goal_spatial := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_y (p1v)) (rpt_y (p2v)) (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )) (PreH2 : (rat_poly_sub_spec_R (rpt_x (p1v)) (rpt_x (p2v)) (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )) (PreH3 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_poly_sub_val_Z ((rpt_y (p1v))) ((rpt_y (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") (rpt_y (p1v)) (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") (rpt_x (p1v)) (rpt_x (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_distance2_entail_wit_2 := 
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rat_point_distance2_dy_val_Z (p1v) (p2v)) (rat_poly_square_val_Z ((rat_point_distance2_dy_val_Z (p1v) (p2v)))) )) (PreH2 : (rat_poly_square_spec_R (rat_point_distance2_dx_val_Z (p1v) (p2v)) (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )) (PreH3 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_poly_square_val_Z ((rat_point_distance2_dy_val_Z (p1v) (p2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_point_distance2_guard_Z p1v p2v ) ”
  &&  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rat_point_distance2_dy_val_Z (p1v) (p2v)) (rat_poly_square_val_Z ((rat_point_distance2_dy_val_Z (p1v) (p2v)))) )) (PreH2 : (rat_poly_square_spec_R (rat_point_distance2_dx_val_Z (p1v) (p2v)) (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )) (PreH3 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_poly_square_val_Z ((rat_point_distance2_dy_val_Z (p1v) (p2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_point_distance2_entail_wit_2_split_goal_spatial := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rat_point_distance2_dy_val_Z (p1v) (p2v)) (rat_poly_square_val_Z ((rat_point_distance2_dy_val_Z (p1v) (p2v)))) )) (PreH2 : (rat_poly_square_spec_R (rat_point_distance2_dx_val_Z (p1v) (p2v)) (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )) (PreH3 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_poly_square_val_Z ((rat_point_distance2_dy_val_Z (p1v) (p2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_distance2_return_wit_1 := 
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_point_distance2_dx2_val_Z (p1v) (p2v)) (rat_point_distance2_dy2_val_Z (p1v) (p2v)) (rat_poly_add_val_Z ((rat_point_distance2_dx2_val_Z (p1v) (p2v))) ((rat_point_distance2_dy2_val_Z (p1v) (p2v)))) )) (PreH2 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z out_pre (rat_poly_add_val_Z ((rat_point_distance2_dx2_val_Z (p1v) (p2v))) ((rat_point_distance2_dy2_val_Z (p1v) (p2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_point_distance2_spec_R p1v p2v rv ) ”
  &&  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z out_pre rv )
  **  (rat_point_distance2_workspace_store_Z ws_pre p1v p2v )
) \/
(
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_point_distance2_dx2_val_Z (p1v) (p2v)) (rat_point_distance2_dy2_val_Z (p1v) (p2v)) (rat_poly_add_val_Z ((rat_point_distance2_dx2_val_Z (p1v) (p2v))) ((rat_point_distance2_dy2_val_Z (p1v) (p2v)))) )) (PreH2 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z out_pre (rat_poly_add_val_Z ((rat_point_distance2_dx2_val_Z (p1v) (p2v))) ((rat_point_distance2_dy2_val_Z (p1v) (p2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_point_distance2_spec_R p1v p2v rv ) ”
  &&  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z out_pre rv )
).

Definition rat_point_distance2_partial_solve_wit_1_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_point_distance2_guard_Z p1v p2v )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_point_distance2_workspace_Z ws_pre p1v p2v )
|--
  “ (rat_poly_sub_guard_Z (rpt_x (p1v)) (rpt_x (p2v)) ) ”
.

Definition rat_point_distance2_partial_solve_wit_1_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_point_distance2_workspace_Z ws_pre p1v p2v )
|--
  “ (rat_poly_sub_guard_Z (rpt_x (p1v)) (rpt_x (p2v)) ) ” 
  &&  “ (rat_point_distance2_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_distance2_partial_solve_wit_1 := rat_point_distance2_partial_solve_wit_1_pure -> rat_point_distance2_partial_solve_wit_1_aux.

Definition rat_point_distance2_partial_solve_wit_2_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_x (p1v)) (rpt_x (p2v)) (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )) (PreH2 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") (rpt_x (p1v)) (rpt_x (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rpt_y (p1v)) (rpt_y (p2v)) ) ”
.

Definition rat_point_distance2_partial_solve_wit_2_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rpt_x (p1v)) (rpt_x (p2v)) (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )) (PreH2 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") (rpt_x (p1v)) (rpt_x (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rpt_y (p1v)) (rpt_y (p2v)) ) ” 
  &&  “ (rat_poly_sub_spec_R (rpt_x (p1v)) (rpt_x (p2v)) (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) ) ” 
  &&  “ (rat_point_distance2_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "y") (rpt_y (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "y") (rpt_y (p2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_Z &((p1_pre)  # "rat_point" ->ₛ "x") (rpt_x (p1v)) )
  **  (rat_poly_store_Z &((p2_pre)  # "rat_point" ->ₛ "x") (rpt_x (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_poly_sub_val_Z ((rpt_x (p1v))) ((rpt_x (p2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") (rpt_x (p1v)) (rpt_x (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_distance2_partial_solve_wit_2 := rat_point_distance2_partial_solve_wit_2_pure -> rat_point_distance2_partial_solve_wit_2_aux.

Definition rat_point_distance2_partial_solve_wit_3_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_point_distance2_guard_Z p1v p2v )) ,
  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rat_point_distance2_dx_val_Z (p1v) (p2v)) ) ”
.

Definition rat_point_distance2_partial_solve_wit_3_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rat_point_distance2_dx_val_Z (p1v) (p2v)) ) ” 
  &&  “ (rat_point_distance2_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_distance2_partial_solve_wit_3 := rat_point_distance2_partial_solve_wit_3_pure -> rat_point_distance2_partial_solve_wit_3_aux.

Definition rat_point_distance2_partial_solve_wit_4_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rat_point_distance2_dx_val_Z (p1v) (p2v)) (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )) (PreH2 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )
  **  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rat_point_distance2_dy_val_Z (p1v) (p2v)) ) ”
.

Definition rat_point_distance2_partial_solve_wit_4_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rat_point_distance2_dx_val_Z (p1v) (p2v)) (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )) (PreH2 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rat_point_distance2_dy_val_Z (p1v) (p2v)) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_point_distance2_dx_val_Z (p1v) (p2v)) (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) ) ” 
  &&  “ (rat_point_distance2_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_poly_square_val_Z ((rat_point_distance2_dx_val_Z (p1v) (p2v)))) )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_distance2_partial_solve_wit_4 := rat_point_distance2_partial_solve_wit_4_pure -> rat_point_distance2_partial_solve_wit_4_aux.

Definition rat_point_distance2_partial_solve_wit_5_pure := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_point_distance2_guard_Z p1v p2v )) ,
  ((( &( "p1" ) )) # Ptr  |-> p1_pre)
  **  ((( &( "p2" ) )) # Ptr  |-> p2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_point_distance2_dx2_val_Z (p1v) (p2v)) (rat_point_distance2_dy2_val_Z (p1v) (p2v)) ) ”
.

Definition rat_point_distance2_partial_solve_wit_5_aux := 
forall (p2_pre: Z) (p1_pre: Z) (out_pre: Z) (ws_pre: Z) (p2v: rat_point_val) (p1v: rat_point_val) (PreH1 : (rat_point_distance2_guard_Z p1v p2v )) ,
  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_point_distance2_dx2_val_Z (p1v) (p2v)) (rat_point_distance2_dy2_val_Z (p1v) (p2v)) ) ” 
  &&  “ (rat_point_distance2_guard_Z p1v p2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx2") (rat_point_distance2_dx2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy2") (rat_point_distance2_dy2_val_Z (p1v) (p2v)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "sum_ws") )
  **  (rat_point_store_Z p1_pre p1v )
  **  (rat_point_store_Z p2_pre p2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx") (rat_point_distance2_dx_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dx_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy") (rat_point_distance2_dy_val_Z (p1v) (p2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_distance2_workspace" ->ₛ "dy_ws") )
.

Definition rat_point_distance2_partial_solve_wit_5 := rat_point_distance2_partial_solve_wit_5_pure -> rat_point_distance2_partial_solve_wit_5_aux.

(*----- Function rat_point_line_distance2 -----*)

Definition rat_point_line_distance2_entail_wit_1 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH3 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH3 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_point_line_distance2_entail_wit_1_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH3 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_line_distance2_entail_wit_2 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) (rat_poly_add_val_Z ((rat_point_line_distance2_ax_val_Z (pv) (lv))) ((rat_point_line_distance2_by_val_Z (pv) (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_poly_add_val_Z ((rat_point_line_distance2_ax_val_Z (pv) (lv))) ((rat_point_line_distance2_by_val_Z (pv) (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) (rat_poly_add_val_Z ((rat_point_line_distance2_ax_val_Z (pv) (lv))) ((rat_point_line_distance2_by_val_Z (pv) (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_poly_add_val_Z ((rat_point_line_distance2_ax_val_Z (pv) (lv))) ((rat_point_line_distance2_by_val_Z (pv) (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
).

Definition rat_point_line_distance2_entail_wit_2_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) (rat_poly_add_val_Z ((rat_point_line_distance2_ax_val_Z (pv) (lv))) ((rat_point_line_distance2_by_val_Z (pv) (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_poly_add_val_Z ((rat_point_line_distance2_ax_val_Z (pv) (lv))) ((rat_point_line_distance2_by_val_Z (pv) (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
.

Definition rat_point_line_distance2_entail_wit_3 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) (rat_poly_add_val_Z ((rat_point_line_distance2_eval_sum_val_Z (pv) (lv))) ((rlv_C (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_poly_add_val_Z ((rat_point_line_distance2_eval_sum_val_Z (pv) (lv))) ((rlv_C (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
|--
  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) (rat_poly_add_val_Z ((rat_point_line_distance2_eval_sum_val_Z (pv) (lv))) ((rlv_C (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_poly_add_val_Z ((rat_point_line_distance2_eval_sum_val_Z (pv) (lv))) ((rlv_C (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
).

Definition rat_point_line_distance2_entail_wit_3_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) (rat_poly_add_val_Z ((rat_point_line_distance2_eval_sum_val_Z (pv) (lv))) ((rlv_C (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_poly_add_val_Z ((rat_point_line_distance2_eval_sum_val_Z (pv) (lv))) ((rlv_C (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
.

Definition rat_point_line_distance2_entail_wit_4 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rlv_B (lv)) (rat_poly_square_val_Z ((rlv_B (lv)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_A (lv)) (rat_poly_square_val_Z ((rlv_A (lv)))) )) (PreH3 : (rat_poly_square_spec_R (rat_point_line_distance2_eval_val_Z (pv) (lv)) (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )) (PreH4 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_poly_square_val_Z ((rlv_B (lv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_poly_square_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
|--
  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rlv_B (lv)) (rat_poly_square_val_Z ((rlv_B (lv)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_A (lv)) (rat_poly_square_val_Z ((rlv_A (lv)))) )) (PreH3 : (rat_poly_square_spec_R (rat_point_line_distance2_eval_val_Z (pv) (lv)) (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )) (PreH4 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_poly_square_val_Z ((rlv_B (lv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_poly_square_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
).

Definition rat_point_line_distance2_entail_wit_4_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rlv_B (lv)) (rat_poly_square_val_Z ((rlv_B (lv)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_A (lv)) (rat_poly_square_val_Z ((rlv_A (lv)))) )) (PreH3 : (rat_poly_square_spec_R (rat_point_line_distance2_eval_val_Z (pv) (lv)) (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )) (PreH4 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_poly_square_val_Z ((rlv_B (lv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_poly_square_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
.

Definition rat_point_line_distance2_entail_wit_5 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) (rat_poly_add_val_Z ((rat_line_norm2_A2_val_Z (lv))) ((rat_line_norm2_B2_val_Z (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_poly_add_val_Z ((rat_line_norm2_A2_val_Z (lv))) ((rat_line_norm2_B2_val_Z (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_line_norm2_val_Z (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) (rat_poly_add_val_Z ((rat_line_norm2_A2_val_Z (lv))) ((rat_line_norm2_B2_val_Z (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_poly_add_val_Z ((rat_line_norm2_A2_val_Z (lv))) ((rat_line_norm2_B2_val_Z (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_line_norm2_val_Z (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_point_line_distance2_entail_wit_5_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) (rat_poly_add_val_Z ((rat_line_norm2_A2_val_Z (lv))) ((rat_line_norm2_B2_val_Z (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_poly_add_val_Z ((rat_line_norm2_A2_val_Z (lv))) ((rat_line_norm2_B2_val_Z (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_line_norm2_val_Z (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_line_distance2_return_wit_1 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_div_spec_R (rat_point_line_distance2_eval2_val_Z (pv) (lv)) (rat_line_norm2_val_Z (lv)) (rat_poly_div_val_Z ((rat_point_line_distance2_eval2_val_Z (pv) (lv))) ((rat_line_norm2_val_Z (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_line_norm2_val_Z (lv)) )
  **  (rat_poly_store_Z out_pre (rat_poly_div_val_Z ((rat_point_line_distance2_eval2_val_Z (pv) (lv))) ((rat_line_norm2_val_Z (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_point_line_distance2_spec_R pv lv rv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z out_pre rv )
  **  (rat_point_line_distance2_workspace_store_Z ws_pre pv lv )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_div_spec_R (rat_point_line_distance2_eval2_val_Z (pv) (lv)) (rat_line_norm2_val_Z (lv)) (rat_poly_div_val_Z ((rat_point_line_distance2_eval2_val_Z (pv) (lv))) ((rat_line_norm2_val_Z (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_line_norm2_val_Z (lv)) )
  **  (rat_poly_store_Z out_pre (rat_poly_div_val_Z ((rat_point_line_distance2_eval2_val_Z (pv) (lv))) ((rat_line_norm2_val_Z (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
|--
  EX (rv: rat_poly_val) ,
  “ (rat_point_line_distance2_spec_R pv lv rv ) ”
  &&  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_line_norm2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z out_pre rv )
).

Definition rat_point_line_distance2_partial_solve_wit_1_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_point_line_distance2_workspace_Z ws_pre pv lv )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (lv)) (rpt_x (pv)) ) ”
.

Definition rat_point_line_distance2_partial_solve_wit_1_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_point_line_distance2_workspace_Z ws_pre pv lv )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (lv)) (rpt_x (pv)) ) ” 
  &&  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_line_distance2_partial_solve_wit_1 := rat_point_line_distance2_partial_solve_wit_1_pure -> rat_point_line_distance2_partial_solve_wit_1_aux.

Definition rat_point_line_distance2_partial_solve_wit_2_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (lv)) (rpt_y (pv)) ) ”
.

Definition rat_point_line_distance2_partial_solve_wit_2_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (lv)) (rpt_y (pv)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) ) ” 
  &&  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_line_distance2_partial_solve_wit_2 := rat_point_line_distance2_partial_solve_wit_2_pure -> rat_point_line_distance2_partial_solve_wit_2_aux.

Definition rat_point_line_distance2_partial_solve_wit_3_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) ) ”
.

Definition rat_point_line_distance2_partial_solve_wit_3_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) ) ” 
  &&  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_line_distance2_partial_solve_wit_3 := rat_point_line_distance2_partial_solve_wit_3_pure -> rat_point_line_distance2_partial_solve_wit_3_aux.

Definition rat_point_line_distance2_partial_solve_wit_4_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
|--
  “ (rat_poly_add_guard_Z (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) ) ”
.

Definition rat_point_line_distance2_partial_solve_wit_4_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
|--
  “ (rat_poly_add_guard_Z (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) ) ” 
  &&  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
.

Definition rat_point_line_distance2_partial_solve_wit_4 := rat_point_line_distance2_partial_solve_wit_4_pure -> rat_point_line_distance2_partial_solve_wit_4_aux.

Definition rat_point_line_distance2_partial_solve_wit_5_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
|--
  “ (rat_poly_square_guard_Z (rat_point_line_distance2_eval_val_Z (pv) (lv)) ) ”
.

Definition rat_point_line_distance2_partial_solve_wit_5_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
|--
  “ (rat_poly_square_guard_Z (rat_point_line_distance2_eval_val_Z (pv) (lv)) ) ” 
  &&  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
.

Definition rat_point_line_distance2_partial_solve_wit_5 := rat_point_line_distance2_partial_solve_wit_5_pure -> rat_point_line_distance2_partial_solve_wit_5_aux.

Definition rat_point_line_distance2_partial_solve_wit_6_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rat_point_line_distance2_eval_val_Z (pv) (lv)) (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
|--
  “ (rat_poly_square_guard_Z (rlv_A (lv)) ) ”
.

Definition rat_point_line_distance2_partial_solve_wit_6_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rat_point_line_distance2_eval_val_Z (pv) (lv)) (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )) (PreH2 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
|--
  “ (rat_poly_square_guard_Z (rlv_A (lv)) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_point_line_distance2_eval_val_Z (pv) (lv)) (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) ) ” 
  &&  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
.

Definition rat_point_line_distance2_partial_solve_wit_6 := rat_point_line_distance2_partial_solve_wit_6_pure -> rat_point_line_distance2_partial_solve_wit_6_aux.

Definition rat_point_line_distance2_partial_solve_wit_7_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rlv_A (lv)) (rat_poly_square_val_Z ((rlv_A (lv)))) )) (PreH2 : (rat_poly_square_spec_R (rat_point_line_distance2_eval_val_Z (pv) (lv)) (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )) (PreH3 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_poly_square_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
|--
  “ (rat_poly_square_guard_Z (rlv_B (lv)) ) ”
.

Definition rat_point_line_distance2_partial_solve_wit_7_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_square_spec_R (rlv_A (lv)) (rat_poly_square_val_Z ((rlv_A (lv)))) )) (PreH2 : (rat_poly_square_spec_R (rat_point_line_distance2_eval_val_Z (pv) (lv)) (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )) (PreH3 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_poly_square_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
|--
  “ (rat_poly_square_guard_Z (rlv_B (lv)) ) ” 
  &&  “ (rat_poly_square_spec_R (rlv_A (lv)) (rat_poly_square_val_Z ((rlv_A (lv)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_point_line_distance2_eval_val_Z (pv) (lv)) (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) ) ” 
  &&  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_poly_square_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_poly_square_val_Z ((rat_point_line_distance2_eval_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
.

Definition rat_point_line_distance2_partial_solve_wit_7 := rat_point_line_distance2_partial_solve_wit_7_pure -> rat_point_line_distance2_partial_solve_wit_7_aux.

Definition rat_point_line_distance2_partial_solve_wit_8_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
|--
  “ (rat_poly_add_guard_Z (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) ) ”
.

Definition rat_point_line_distance2_partial_solve_wit_8_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
|--
  “ (rat_poly_add_guard_Z (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) ) ” 
  &&  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_point_line_distance2_partial_solve_wit_8 := rat_point_line_distance2_partial_solve_wit_8_pure -> rat_point_line_distance2_partial_solve_wit_8_aux.

Definition rat_point_line_distance2_partial_solve_wit_9_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_line_norm2_val_Z (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_div_guard_Z (rat_point_line_distance2_eval2_val_Z (pv) (lv)) (rat_line_norm2_val_Z (lv)) ) ”
.

Definition rat_point_line_distance2_partial_solve_wit_9_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_point_line_distance2_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_line_norm2_val_Z (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_div_guard_Z (rat_point_line_distance2_eval2_val_Z (pv) (lv)) (rat_line_norm2_val_Z (lv)) ) ” 
  &&  “ (rat_point_line_distance2_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval2") (rat_point_line_distance2_eval2_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm2") (rat_line_norm2_val_Z (lv)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "ax") (rat_point_line_distance2_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "by") (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_sum_ws") (rat_point_line_distance2_ax_val_Z (pv) (lv)) (rat_point_line_distance2_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval") (rat_point_line_distance2_eval_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "eval_ws") (rat_point_line_distance2_eval_sum_val_Z (pv) (lv)) (rlv_C (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "A2") (rat_line_norm2_A2_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "B2") (rat_line_norm2_B2_val_Z (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_point_line_distance2_workspace" ->ₛ "norm_ws") (rat_line_norm2_A2_val_Z (lv)) (rat_line_norm2_B2_val_Z (lv)) )
.

Definition rat_point_line_distance2_partial_solve_wit_9 := rat_point_line_distance2_partial_solve_wit_9_pure -> rat_point_line_distance2_partial_solve_wit_9_aux.

(*----- Function rat_parallel_line_distance2 -----*)

Definition rat_parallel_line_distance2_entail_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l2v)) (rlv_A (l1v)) (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH3 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l2v)) (rlv_A (l1v)) (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH3 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_parallel_line_distance2_entail_wit_1_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l2v)) (rlv_A (l1v)) (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH3 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_entail_wit_2 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l2v)) (rlv_B (l1v)) (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )) (PreH3 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l2v)) (rlv_B (l1v)) (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )) (PreH3 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_parallel_line_distance2_entail_wit_2_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l2v)) (rlv_B (l1v)) (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )) (PreH3 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_poly_mul_val_Z ((rlv_C (l2v))) ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_entail_wit_3 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_parallel_line_distance2_entail_wit_3_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_entail_wit_4 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rlv_B (l2v)) (rat_poly_square_val_Z ((rlv_B (l2v)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_A (l2v)) (rat_poly_square_val_Z ((rlv_A (l2v)))) )) (PreH3 : (rat_poly_square_spec_R (rlv_B (l1v)) (rat_poly_square_val_Z ((rlv_B (l1v)))) )) (PreH4 : (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) )) (PreH5 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH6 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH7 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_poly_square_val_Z ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_poly_square_val_Z ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_poly_square_val_Z ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rlv_B (l2v)) (rat_poly_square_val_Z ((rlv_B (l2v)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_A (l2v)) (rat_poly_square_val_Z ((rlv_A (l2v)))) )) (PreH3 : (rat_poly_square_spec_R (rlv_B (l1v)) (rat_poly_square_val_Z ((rlv_B (l1v)))) )) (PreH4 : (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) )) (PreH5 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH6 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH7 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_poly_square_val_Z ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_poly_square_val_Z ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_poly_square_val_Z ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_parallel_line_distance2_entail_wit_4_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rlv_B (l2v)) (rat_poly_square_val_Z ((rlv_B (l2v)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_A (l2v)) (rat_poly_square_val_Z ((rlv_A (l2v)))) )) (PreH3 : (rat_poly_square_spec_R (rlv_B (l1v)) (rat_poly_square_val_Z ((rlv_B (l1v)))) )) (PreH4 : (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) )) (PreH5 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH6 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH7 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_poly_square_val_Z ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_poly_square_val_Z ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_poly_square_val_Z ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_entail_wit_5 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_add_spec_R (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_poly_add_spec_R (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_poly_add_spec_R (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_poly_add_val_Z ((rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_add_spec_R (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_poly_add_spec_R (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_poly_add_spec_R (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_poly_add_val_Z ((rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_parallel_line_distance2_entail_wit_5_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_add_spec_R (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_poly_add_spec_R (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_poly_add_spec_R (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_poly_add_val_Z ((rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_entail_wit_6 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) (rat_poly_mul_val_Z ((rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_poly_mul_val_Z ((rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) (rat_poly_mul_val_Z ((rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_poly_mul_val_Z ((rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
).

Definition rat_parallel_line_distance2_entail_wit_6_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) (rat_poly_mul_val_Z ((rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_poly_mul_val_Z ((rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_return_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_div_spec_R (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z out_pre (rat_poly_div_val_Z ((rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
|--
  “ (rat_parallel_line_distance2_spec_R l1v l2v (rat_parallel_line_distance2_val_Z (l1v) (l2v)) ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z out_pre (rat_parallel_line_distance2_val_Z (l1v) (l2v)) )
  **  (rat_parallel_line_distance2_workspace_store_Z ws_pre l1v l2v )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_div_spec_R (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z out_pre (rat_poly_div_val_Z ((rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
|--
  “ (rat_parallel_line_distance2_spec_R l1v l2v (rat_parallel_line_distance2_val_Z (l1v) (l2v)) ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z out_pre (rat_parallel_line_distance2_val_Z (l1v) (l2v)) )
  **  (rat_parallel_line_distance2_workspace_store_Z ws_pre l1v l2v )
).

Definition rat_parallel_line_distance2_return_wit_1_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_div_spec_R (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z out_pre (rat_poly_div_val_Z ((rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
|--
  “ (rat_parallel_line_distance2_spec_R l1v l2v (rat_parallel_line_distance2_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_return_wit_1_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_div_spec_R (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) (rat_poly_div_val_Z ((rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z out_pre (rat_poly_div_val_Z ((rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
|--
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z out_pre (rat_parallel_line_distance2_val_Z (l1v) (l2v)) )
  **  (rat_parallel_line_distance2_workspace_store_Z ws_pre l1v l2v )
.

Definition rat_parallel_line_distance2_partial_solve_wit_1_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_parallel_line_distance2_workspace_Z ws_pre l1v l2v )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l1v)) (rlv_A (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_1_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_parallel_line_distance2_workspace_Z ws_pre l1v l2v )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l1v)) (rlv_A (l2v)) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_1 := rat_parallel_line_distance2_partial_solve_wit_1_pure -> rat_parallel_line_distance2_partial_solve_wit_1_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_2_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l2v)) (rlv_A (l1v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_2_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l2v)) (rlv_A (l1v)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_2 := rat_parallel_line_distance2_partial_solve_wit_2_pure -> rat_parallel_line_distance2_partial_solve_wit_2_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_3_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_3_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_3 := rat_parallel_line_distance2_partial_solve_wit_3_pure -> rat_parallel_line_distance2_partial_solve_wit_3_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_4_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l1v)) (rlv_B (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_4_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l1v)) (rlv_B (l2v)) ) ” 
  &&  “ (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_4 := rat_parallel_line_distance2_partial_solve_wit_4_pure -> rat_parallel_line_distance2_partial_solve_wit_4_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_5_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )) (PreH2 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l2v)) (rlv_B (l1v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_5_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )) (PreH2 : (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_C (l2v)) (rlv_B (l1v)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_C (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) ) ” 
  &&  “ (rat_poly_sub_spec_R (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_poly_mul_val_Z ((rlv_C (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_poly_sub_val_Z ((rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_5 := rat_parallel_line_distance2_partial_solve_wit_5_pure -> rat_parallel_line_distance2_partial_solve_wit_5_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_6_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_6_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_sub_guard_Z (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_6 := rat_parallel_line_distance2_partial_solve_wit_6_pure -> rat_parallel_line_distance2_partial_solve_wit_6_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_7_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_7_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_7 := rat_parallel_line_distance2_partial_solve_wit_7_pure -> rat_parallel_line_distance2_partial_solve_wit_7_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_8_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_8_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_8 := rat_parallel_line_distance2_partial_solve_wit_8_pure -> rat_parallel_line_distance2_partial_solve_wit_8_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_9_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rlv_A (l1v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_9_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rlv_A (l1v)) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_9 := rat_parallel_line_distance2_partial_solve_wit_9_pure -> rat_parallel_line_distance2_partial_solve_wit_9_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_10_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) )) (PreH2 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rlv_B (l1v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_10_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) )) (PreH2 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rlv_B (l1v)) ) ” 
  &&  “ (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_10 := rat_parallel_line_distance2_partial_solve_wit_10_pure -> rat_parallel_line_distance2_partial_solve_wit_10_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_11_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rlv_B (l1v)) (rat_poly_square_val_Z ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) )) (PreH3 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH5 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_poly_square_val_Z ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rlv_A (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_11_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rlv_B (l1v)) (rat_poly_square_val_Z ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) )) (PreH3 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH4 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH5 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_poly_square_val_Z ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rlv_A (l2v)) ) ” 
  &&  “ (rat_poly_square_spec_R (rlv_B (l1v)) (rat_poly_square_val_Z ((rlv_B (l1v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_poly_square_val_Z ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_11 := rat_parallel_line_distance2_partial_solve_wit_11_pure -> rat_parallel_line_distance2_partial_solve_wit_11_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_12_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rlv_A (l2v)) (rat_poly_square_val_Z ((rlv_A (l2v)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_B (l1v)) (rat_poly_square_val_Z ((rlv_B (l1v)))) )) (PreH3 : (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) )) (PreH4 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH5 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH6 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_poly_square_val_Z ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_poly_square_val_Z ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rlv_B (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_12_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_square_spec_R (rlv_A (l2v)) (rat_poly_square_val_Z ((rlv_A (l2v)))) )) (PreH2 : (rat_poly_square_spec_R (rlv_B (l1v)) (rat_poly_square_val_Z ((rlv_B (l1v)))) )) (PreH3 : (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) )) (PreH4 : (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )) (PreH5 : (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )) (PreH6 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_poly_square_val_Z ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_poly_square_val_Z ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_square_guard_Z (rlv_B (l2v)) ) ” 
  &&  “ (rat_poly_square_spec_R (rlv_A (l2v)) (rat_poly_square_val_Z ((rlv_A (l2v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rlv_B (l1v)) (rat_poly_square_val_Z ((rlv_B (l1v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rlv_A (l1v)) (rat_poly_square_val_Z ((rlv_A (l1v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_poly_square_spec_R (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_poly_square_val_Z ((rlv_A (l2v)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_poly_square_val_Z ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_poly_square_val_Z ((rlv_A (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_v_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_poly_square_val_Z ((rat_parallel_line_distance2_u_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_12 := rat_parallel_line_distance2_partial_solve_wit_12_pure -> rat_parallel_line_distance2_partial_solve_wit_12_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_13_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_13_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_13 := rat_parallel_line_distance2_partial_solve_wit_13_pure -> rat_parallel_line_distance2_partial_solve_wit_13_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_14_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_add_spec_R (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_14_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_add_spec_R (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_poly_add_spec_R (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_14 := rat_parallel_line_distance2_partial_solve_wit_14_pure -> rat_parallel_line_distance2_partial_solve_wit_14_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_15_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_add_spec_R (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_poly_add_spec_R (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_15_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_add_spec_R (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_poly_add_spec_R (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_add_guard_Z (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_poly_add_spec_R (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_poly_add_spec_R (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_poly_add_val_Z ((rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_poly_add_val_Z ((rat_parallel_line_distance2_u2_val_Z (l1v) (l2v))) ((rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_15 := rat_parallel_line_distance2_partial_solve_wit_15_pure -> rat_parallel_line_distance2_partial_solve_wit_15_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_16_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_16_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
.

Definition rat_parallel_line_distance2_partial_solve_wit_16 := rat_parallel_line_distance2_partial_solve_wit_16_pure -> rat_parallel_line_distance2_partial_solve_wit_16_aux.

Definition rat_parallel_line_distance2_partial_solve_wit_17_pure := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_div_guard_Z (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) ) ”
.

Definition rat_parallel_line_distance2_partial_solve_wit_17_aux := 
forall (l2_pre: Z) (l1_pre: Z) (out_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_parallel_line_distance2_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
|--
  “ (rat_poly_div_guard_Z (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_parallel_line_distance2_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator") (rat_parallel_line_distance2_numerator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "denominator") (rat_parallel_line_distance2_denominator_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z out_pre )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1a2") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2a1") (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u") (rat_parallel_line_distance2_u_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u_ws") (rat_parallel_line_distance2_c1a2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2a1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c1b2") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "c2b1") (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v") (rat_parallel_line_distance2_v_val_Z (l1v) (l2v)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v_ws") (rat_parallel_line_distance2_c1b2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_c2b1_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "u2") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "v2") (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "numerator_ws") (rat_parallel_line_distance2_u2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_v2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A1_2") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B1_2") (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1") (rat_parallel_line_distance2_norm1_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm1_ws") (rat_parallel_line_distance2_A1_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B1_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "A2_2") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "B2_2") (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2") (rat_parallel_line_distance2_norm2_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_parallel_line_distance2_workspace" ->ₛ "norm2_ws") (rat_parallel_line_distance2_A2_2_val_Z (l1v) (l2v)) (rat_parallel_line_distance2_B2_2_val_Z (l1v) (l2v)) )
.

Definition rat_parallel_line_distance2_partial_solve_wit_17 := rat_parallel_line_distance2_partial_solve_wit_17_pure -> rat_parallel_line_distance2_partial_solve_wit_17_aux.

(*----- Function rat_lines_parallel -----*)

Definition rat_lines_parallel_entail_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l2v)) (rlv_B (l1v)) (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH3 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
|--
  “ (rat_lines_parallel_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l2v)) (rlv_B (l1v)) (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH3 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
).

Definition rat_lines_parallel_entail_wit_1_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l2v)) (rlv_B (l1v)) (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH3 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_poly_mul_val_Z ((rlv_A (l2v))) ((rlv_B (l1v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
.

Definition rat_lines_parallel_return_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (retval: Z) (PreH1 : (rat_poly_eq_result_spec_R (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) retval )) (PreH2 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_eq_workspace_result_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
|--
  “ (rat_lines_parallel_spec_R l1v l2v retval ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_lines_parallel_workspace_store_Z ws_pre l1v l2v )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (retval: Z) (PreH1 : (rat_poly_eq_result_spec_R (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) retval )) (PreH2 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_eq_workspace_result_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
|--
  “ (rat_lines_parallel_spec_R l1v l2v retval ) ”
  &&  (rat_poly_eq_workspace_result_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
).

Definition rat_lines_parallel_return_wit_1_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (retval: Z) (PreH1 : (rat_poly_eq_result_spec_R (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) retval )) (PreH2 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_eq_workspace_result_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
|--
  “ (rat_lines_parallel_spec_R l1v l2v retval ) ”
.

Definition rat_lines_parallel_return_wit_1_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (retval: Z) (PreH1 : (rat_poly_eq_result_spec_R (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) retval )) (PreH2 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_eq_workspace_result_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
|--
  (rat_poly_eq_workspace_result_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
.

Definition rat_lines_parallel_partial_solve_wit_1_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_lines_parallel_workspace_Z ws_pre l1v l2v )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l1v)) (rlv_B (l2v)) ) ”
.

Definition rat_lines_parallel_partial_solve_wit_1_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_lines_parallel_workspace_Z ws_pre l1v l2v )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l1v)) (rlv_B (l2v)) ) ” 
  &&  “ (rat_lines_parallel_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
.

Definition rat_lines_parallel_partial_solve_wit_1 := rat_lines_parallel_partial_solve_wit_1_pure -> rat_lines_parallel_partial_solve_wit_1_aux.

Definition rat_lines_parallel_partial_solve_wit_2_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH2 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l2v)) (rlv_B (l1v)) ) ”
.

Definition rat_lines_parallel_partial_solve_wit_2_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )) (PreH2 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l2v)) (rlv_B (l1v)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) ) ” 
  &&  “ (rat_lines_parallel_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
.

Definition rat_lines_parallel_partial_solve_wit_2 := rat_lines_parallel_partial_solve_wit_2_pure -> rat_lines_parallel_partial_solve_wit_2_aux.

Definition rat_lines_parallel_partial_solve_wit_3_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
|--
  “ (rat_poly_eq_guard_Z (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) ) ”
.

Definition rat_lines_parallel_partial_solve_wit_3_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_lines_parallel_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
|--
  “ (rat_poly_eq_guard_Z (rat_lines_parallel_left_val_Z (l1v) (l2v)) (rat_lines_parallel_right_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_lines_parallel_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "left") (rat_lines_parallel_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "right") (rat_lines_parallel_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_parallel_workspace" ->ₛ "eq_ws") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
.

Definition rat_lines_parallel_partial_solve_wit_3 := rat_lines_parallel_partial_solve_wit_3_pure -> rat_lines_parallel_partial_solve_wit_3_aux.

(*----- Function rat_lines_perpendicular -----*)

Definition rat_lines_perpendicular_entail_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_B (l2v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )) (PreH3 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
|--
  “ (rat_lines_perpendicular_guard_Z l1v l2v ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_B (l2v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )) (PreH3 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
).

Definition rat_lines_perpendicular_entail_wit_1_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (l1v)) (rlv_B (l2v)) (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_B (l2v)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )) (PreH3 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_poly_mul_val_Z ((rlv_B (l1v))) ((rlv_B (l2v)))) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
.

Definition rat_lines_perpendicular_return_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (retval: Z) (PreH1 : (rat_poly_is_zero_spec_R (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) retval )) (PreH2 : (rat_poly_add_spec_R (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
|--
  “ (rat_lines_perpendicular_spec_R l1v l2v retval ) ”
  &&  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_lines_perpendicular_workspace_store_Z ws_pre l1v l2v )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (retval: Z) (PreH1 : (rat_poly_is_zero_spec_R (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) retval )) (PreH2 : (rat_poly_add_spec_R (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
|--
  “ (rat_lines_perpendicular_spec_R l1v l2v retval ) ”
  &&  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") (rat_lines_perpendicular_sum_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
).

Definition rat_lines_perpendicular_return_wit_1_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (retval: Z) (PreH1 : (rat_poly_is_zero_spec_R (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) retval )) (PreH2 : (rat_poly_add_spec_R (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
|--
  “ (rat_lines_perpendicular_spec_R l1v l2v retval ) ”
.

Definition rat_lines_perpendicular_return_wit_1_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (retval: Z) (PreH1 : (rat_poly_is_zero_spec_R (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) retval )) (PreH2 : (rat_poly_add_spec_R (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )) (PreH3 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
|--
  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") (rat_lines_perpendicular_sum_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
.

Definition rat_lines_perpendicular_partial_solve_wit_1_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_lines_perpendicular_workspace_Z ws_pre l1v l2v )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l1v)) (rlv_A (l2v)) ) ”
.

Definition rat_lines_perpendicular_partial_solve_wit_1_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_lines_perpendicular_workspace_Z ws_pre l1v l2v )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (l1v)) (rlv_A (l2v)) ) ” 
  &&  “ (rat_lines_perpendicular_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
.

Definition rat_lines_perpendicular_partial_solve_wit_1 := rat_lines_perpendicular_partial_solve_wit_1_pure -> rat_lines_perpendicular_partial_solve_wit_1_aux.

Definition rat_lines_perpendicular_partial_solve_wit_2_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )) (PreH2 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
|--
  “ (rat_poly_mul_guard_Z (rlv_B (l1v)) (rlv_B (l2v)) ) ”
.

Definition rat_lines_perpendicular_partial_solve_wit_2_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )) (PreH2 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (l1v)) (rlv_B (l2v)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_A (l1v)) (rlv_A (l2v)) (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) ) ” 
  &&  “ (rat_lines_perpendicular_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") (rlv_B (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") (rlv_B (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") (rlv_A (l1v)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") (rlv_A (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_poly_mul_val_Z ((rlv_A (l1v))) ((rlv_A (l2v)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") (rlv_C (l2v)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") (rlv_C (l1v)) )
.

Definition rat_lines_perpendicular_partial_solve_wit_2 := rat_lines_perpendicular_partial_solve_wit_2_pure -> rat_lines_perpendicular_partial_solve_wit_2_aux.

Definition rat_lines_perpendicular_partial_solve_wit_3_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
|--
  “ (rat_poly_add_guard_Z (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) ) ”
.

Definition rat_lines_perpendicular_partial_solve_wit_3_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
|--
  “ (rat_poly_add_guard_Z (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) ) ” 
  &&  “ (rat_lines_perpendicular_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
.

Definition rat_lines_perpendicular_partial_solve_wit_3 := rat_lines_perpendicular_partial_solve_wit_3_pure -> rat_lines_perpendicular_partial_solve_wit_3_aux.

Definition rat_lines_perpendicular_partial_solve_wit_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (l2v: rat_line_val) (l1v: rat_line_val) (PreH1 : (rat_poly_add_spec_R (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )) (PreH2 : (rat_lines_perpendicular_guard_Z l1v l2v )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
|--
  “ (rat_poly_add_spec_R (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) ) ” 
  &&  “ (rat_lines_perpendicular_guard_Z l1v l2v ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum") (rat_poly_add_val_Z ((rat_lines_perpendicular_left_val_Z (l1v) (l2v))) ((rat_lines_perpendicular_right_val_Z (l1v) (l2v)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "left") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "right") (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_lines_perpendicular_workspace" ->ₛ "sum_ws") (rat_lines_perpendicular_left_val_Z (l1v) (l2v)) (rat_lines_perpendicular_right_val_Z (l1v) (l2v)) )
  **  (rat_line_store_Z l1_pre l1v )
  **  (rat_line_store_Z l2_pre l2v )
.

(*----- Function rat_line_through_point_parallel -----*)

Definition rat_line_through_point_parallel_entail_wit_1 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH3 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_line_through_point_parallel_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH3 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
).

Definition rat_line_through_point_parallel_entail_wit_1_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH3 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
.

Definition rat_line_through_point_parallel_entail_wit_2 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) (rat_poly_add_val_Z ((rat_line_through_point_parallel_ax_val_Z (pv) (lv))) ((rat_line_through_point_parallel_by_val_Z (pv) (lv)))) )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_poly_add_val_Z ((rat_line_through_point_parallel_ax_val_Z (pv) (lv))) ((rat_line_through_point_parallel_by_val_Z (pv) (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
|--
  “ (rat_line_through_point_parallel_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) (rat_poly_add_val_Z ((rat_line_through_point_parallel_ax_val_Z (pv) (lv))) ((rat_line_through_point_parallel_by_val_Z (pv) (lv)))) )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_poly_add_val_Z ((rat_line_through_point_parallel_ax_val_Z (pv) (lv))) ((rat_line_through_point_parallel_by_val_Z (pv) (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
).

Definition rat_line_through_point_parallel_entail_wit_2_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_add_spec_R (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) (rat_poly_add_val_Z ((rat_line_through_point_parallel_ax_val_Z (pv) (lv))) ((rat_line_through_point_parallel_by_val_Z (pv) (lv)))) )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_poly_add_val_Z ((rat_line_through_point_parallel_ax_val_Z (pv) (lv))) ((rat_line_through_point_parallel_by_val_Z (pv) (lv)))) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
.

Definition rat_line_through_point_parallel_entail_wit_3 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_neg_spec_R (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) (rat_poly_neg_val_Z ((rat_line_through_point_parallel_sum_val_Z (pv) (lv)))) )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_poly_neg_val_Z ((rat_line_through_point_parallel_sum_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_line_through_point_parallel_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_neg_spec_R (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) (rat_poly_neg_val_Z ((rat_line_through_point_parallel_sum_val_Z (pv) (lv)))) )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_poly_neg_val_Z ((rat_line_through_point_parallel_sum_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
).

Definition rat_line_through_point_parallel_entail_wit_3_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_neg_spec_R (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) (rat_poly_neg_val_Z ((rat_line_through_point_parallel_sum_val_Z (pv) (lv)))) )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_poly_neg_val_Z ((rat_line_through_point_parallel_sum_val_Z (pv) (lv)))) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
.

Definition rat_line_through_point_parallel_return_wit_1 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (rv: rat_line_val) (PreH1 : (rat_line_from_coeffs_spec_Z (rlv_A (lv)) (rlv_B (lv)) (rat_line_through_point_parallel_C_val_Z (pv) (lv)) rv )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
|--
  “ (rat_line_through_point_parallel_spec_R pv lv (rat_line_through_point_parallel_val_Z (pv) (lv)) ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_Z out_pre (rat_line_through_point_parallel_val_Z (pv) (lv)) )
  **  (rat_line_through_point_parallel_workspace_store_Z ws_pre pv lv )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (rv: rat_line_val) (PreH1 : (rat_line_from_coeffs_spec_Z (rlv_A (lv)) (rlv_B (lv)) (rat_line_through_point_parallel_C_val_Z (pv) (lv)) rv )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
|--
  “ (rat_line_through_point_parallel_spec_R pv lv (rat_line_through_point_parallel_val_Z (pv) (lv)) ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z out_pre (rat_line_through_point_parallel_val_Z (pv) (lv)) )
).

Definition rat_line_through_point_parallel_return_wit_1_split_goal_1 := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (rv: rat_line_val) (PreH1 : (rat_line_from_coeffs_spec_Z (rlv_A (lv)) (rlv_B (lv)) (rat_line_through_point_parallel_C_val_Z (pv) (lv)) rv )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
|--
  “ (rat_line_through_point_parallel_spec_R pv lv (rat_line_through_point_parallel_val_Z (pv) (lv)) ) ”
.

Definition rat_line_through_point_parallel_return_wit_1_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (rv: rat_line_val) (PreH1 : (rat_line_from_coeffs_spec_Z (rlv_A (lv)) (rlv_B (lv)) (rat_line_through_point_parallel_C_val_Z (pv) (lv)) rv )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
|--
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z out_pre (rat_line_through_point_parallel_val_Z (pv) (lv)) )
.

Definition rat_line_through_point_parallel_partial_solve_wit_1_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_through_point_parallel_workspace_Z ws_pre pv lv )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (lv)) (rpt_x (pv)) ) ”
.

Definition rat_line_through_point_parallel_partial_solve_wit_1_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_through_point_parallel_workspace_Z ws_pre pv lv )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (lv)) (rpt_x (pv)) ) ” 
  &&  “ (rat_line_through_point_parallel_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_line_store_undef_Z out_pre )
.

Definition rat_line_through_point_parallel_partial_solve_wit_1 := rat_line_through_point_parallel_partial_solve_wit_1_pure -> rat_line_through_point_parallel_partial_solve_wit_1_aux.

Definition rat_line_through_point_parallel_partial_solve_wit_2_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (lv)) (rpt_y (pv)) ) ”
.

Definition rat_line_through_point_parallel_partial_solve_wit_2_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )) (PreH2 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (lv)) (rpt_y (pv)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) ) ” 
  &&  “ (rat_line_through_point_parallel_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_line_store_undef_Z out_pre )
.

Definition rat_line_through_point_parallel_partial_solve_wit_2 := rat_line_through_point_parallel_partial_solve_wit_2_pure -> rat_line_through_point_parallel_partial_solve_wit_2_aux.

Definition rat_line_through_point_parallel_partial_solve_wit_3_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
|--
  “ (rat_poly_add_guard_Z (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) ) ”
.

Definition rat_line_through_point_parallel_partial_solve_wit_3_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
|--
  “ (rat_poly_add_guard_Z (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) ) ” 
  &&  “ (rat_line_through_point_parallel_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
.

Definition rat_line_through_point_parallel_partial_solve_wit_3 := rat_line_through_point_parallel_partial_solve_wit_3_pure -> rat_line_through_point_parallel_partial_solve_wit_3_aux.

Definition rat_line_through_point_parallel_partial_solve_wit_4_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
|--
  “ (rat_poly_neg_guard_Z (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) ) ”
.

Definition rat_line_through_point_parallel_partial_solve_wit_4_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
|--
  “ (rat_poly_neg_guard_Z (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) ) ” 
  &&  “ (rat_line_through_point_parallel_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
.

Definition rat_line_through_point_parallel_partial_solve_wit_4 := rat_line_through_point_parallel_partial_solve_wit_4_pure -> rat_line_through_point_parallel_partial_solve_wit_4_aux.

Definition rat_line_through_point_parallel_partial_solve_wit_5 := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_parallel_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_line_through_point_parallel_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "C") (rat_line_through_point_parallel_C_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "ax") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "by") (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum") (rat_line_through_point_parallel_sum_val_Z (pv) (lv)) )
  **  (rat_poly_add_workspace_result_Z &((ws_pre)  # "rat_line_through_point_parallel_workspace" ->ₛ "sum_ws") (rat_line_through_point_parallel_ax_val_Z (pv) (lv)) (rat_line_through_point_parallel_by_val_Z (pv) (lv)) )
.

(*----- Function rat_line_through_point_perpendicular -----*)

Definition rat_line_through_point_perpendicular_entail_wit_1 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_x (pv)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )) (PreH3 : (rat_poly_neg_spec_R (rlv_A (lv)) (rat_poly_neg_val_Z ((rlv_A (lv)))) )) (PreH4 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_poly_neg_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_line_through_point_perpendicular_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_x (pv)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )) (PreH3 : (rat_poly_neg_spec_R (rlv_A (lv)) (rat_poly_neg_val_Z ((rlv_A (lv)))) )) (PreH4 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_poly_neg_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
).

Definition rat_line_through_point_perpendicular_entail_wit_1_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_B (lv)) (rpt_x (pv)) (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_x (pv)))) )) (PreH2 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )) (PreH3 : (rat_poly_neg_spec_R (rlv_A (lv)) (rat_poly_neg_val_Z ((rlv_A (lv)))) )) (PreH4 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_poly_mul_val_Z ((rlv_B (lv))) ((rpt_x (pv)))) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_poly_neg_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
.

Definition rat_line_through_point_perpendicular_entail_wit_2 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) (rat_poly_sub_val_Z ((rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv))) ((rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)))) )) (PreH2 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_poly_sub_val_Z ((rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv))) ((rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_line_through_point_perpendicular_guard_Z pv lv ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) (rat_poly_sub_val_Z ((rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv))) ((rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)))) )) (PreH2 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_poly_sub_val_Z ((rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv))) ((rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
).

Definition rat_line_through_point_perpendicular_entail_wit_2_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_sub_spec_R (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) (rat_poly_sub_val_Z ((rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv))) ((rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)))) )) (PreH2 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_poly_sub_val_Z ((rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv))) ((rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)))) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
.

Definition rat_line_through_point_perpendicular_return_wit_1 := 
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (rv: rat_line_val) (PreH1 : (rat_line_from_coeffs_spec_Z (rlv_B (lv)) (rat_line_through_point_perpendicular_negA_val_Z (lv)) (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) rv )) (PreH2 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
|--
  “ (rat_line_through_point_perpendicular_spec_R pv lv (rat_line_through_point_perpendicular_val_Z (pv) (lv)) ) ”
  &&  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_Z out_pre (rat_line_through_point_perpendicular_val_Z (pv) (lv)) )
  **  (rat_line_through_point_perpendicular_workspace_store_Z ws_pre pv lv )
) \/
(
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (rv: rat_line_val) (PreH1 : (rat_line_from_coeffs_spec_Z (rlv_B (lv)) (rat_line_through_point_perpendicular_negA_val_Z (lv)) (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) rv )) (PreH2 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
|--
  “ (rat_line_through_point_perpendicular_spec_R pv lv (rat_line_through_point_perpendicular_val_Z (pv) (lv)) ) ”
  &&  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z out_pre (rat_line_through_point_perpendicular_val_Z (pv) (lv)) )
).

Definition rat_line_through_point_perpendicular_return_wit_1_split_goal_1 := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (rv: rat_line_val) (PreH1 : (rat_line_from_coeffs_spec_Z (rlv_B (lv)) (rat_line_through_point_perpendicular_negA_val_Z (lv)) (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) rv )) (PreH2 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
|--
  “ (rat_line_through_point_perpendicular_spec_R pv lv (rat_line_through_point_perpendicular_val_Z (pv) (lv)) ) ”
.

Definition rat_line_through_point_perpendicular_return_wit_1_split_goal_spatial := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (rv: rat_line_val) (PreH1 : (rat_line_from_coeffs_spec_Z (rlv_B (lv)) (rat_line_through_point_perpendicular_negA_val_Z (lv)) (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) rv )) (PreH2 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_line_store_Z out_pre rv )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
|--
  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z out_pre (rat_line_through_point_perpendicular_val_Z (pv) (lv)) )
.

Definition rat_line_through_point_perpendicular_partial_solve_wit_1_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_through_point_perpendicular_workspace_Z ws_pre pv lv )
|--
  “ (rat_poly_neg_guard_Z (rlv_A (lv)) ) ”
.

Definition rat_line_through_point_perpendicular_partial_solve_wit_1_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_line_through_point_perpendicular_workspace_Z ws_pre pv lv )
|--
  “ (rat_poly_neg_guard_Z (rlv_A (lv)) ) ” 
  &&  “ (rat_line_through_point_perpendicular_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_undef_Z out_pre )
.

Definition rat_line_through_point_perpendicular_partial_solve_wit_1 := rat_line_through_point_perpendicular_partial_solve_wit_1_pure -> rat_line_through_point_perpendicular_partial_solve_wit_1_aux.

Definition rat_line_through_point_perpendicular_partial_solve_wit_2_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_neg_spec_R (rlv_A (lv)) (rat_poly_neg_val_Z ((rlv_A (lv)))) )) (PreH2 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_poly_neg_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (lv)) (rpt_y (pv)) ) ”
.

Definition rat_line_through_point_perpendicular_partial_solve_wit_2_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_neg_spec_R (rlv_A (lv)) (rat_poly_neg_val_Z ((rlv_A (lv)))) )) (PreH2 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_poly_neg_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_A (lv)) (rpt_y (pv)) ) ” 
  &&  “ (rat_poly_neg_spec_R (rlv_A (lv)) (rat_poly_neg_val_Z ((rlv_A (lv)))) ) ” 
  &&  “ (rat_line_through_point_perpendicular_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_poly_neg_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_line_store_undef_Z out_pre )
.

Definition rat_line_through_point_perpendicular_partial_solve_wit_2 := rat_line_through_point_perpendicular_partial_solve_wit_2_pure -> rat_line_through_point_perpendicular_partial_solve_wit_2_aux.

Definition rat_line_through_point_perpendicular_partial_solve_wit_3_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )) (PreH2 : (rat_poly_neg_spec_R (rlv_A (lv)) (rat_poly_neg_val_Z ((rlv_A (lv)))) )) (PreH3 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_poly_neg_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (lv)) (rpt_x (pv)) ) ”
.

Definition rat_line_through_point_perpendicular_partial_solve_wit_3_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )) (PreH2 : (rat_poly_neg_spec_R (rlv_A (lv)) (rat_poly_neg_val_Z ((rlv_A (lv)))) )) (PreH3 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_poly_neg_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_poly_mul_guard_Z (rlv_B (lv)) (rpt_x (pv)) ) ” 
  &&  “ (rat_poly_mul_spec_R (rlv_A (lv)) (rpt_y (pv)) (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) ) ” 
  &&  “ (rat_poly_neg_spec_R (rlv_A (lv)) (rat_poly_neg_val_Z ((rlv_A (lv)))) ) ” 
  &&  “ (rat_line_through_point_perpendicular_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "x") (rpt_x (pv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_poly_store_Z &((p_pre)  # "rat_point" ->ₛ "y") (rpt_y (pv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_poly_mul_val_Z ((rlv_A (lv))) ((rpt_y (pv)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_poly_neg_val_Z ((rlv_A (lv)))) )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_line_store_undef_Z out_pre )
.

Definition rat_line_through_point_perpendicular_partial_solve_wit_3 := rat_line_through_point_perpendicular_partial_solve_wit_3_pure -> rat_line_through_point_perpendicular_partial_solve_wit_3_aux.

Definition rat_line_through_point_perpendicular_partial_solve_wit_4_pure := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
|--
  “ (rat_poly_sub_guard_Z (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) ) ”
.

Definition rat_line_through_point_perpendicular_partial_solve_wit_4_aux := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
|--
  “ (rat_poly_sub_guard_Z (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) ) ” 
  &&  “ (rat_line_through_point_perpendicular_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") )
  **  (rat_poly_workspace_undef_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_line_store_undef_Z out_pre )
.

Definition rat_line_through_point_perpendicular_partial_solve_wit_4 := rat_line_through_point_perpendicular_partial_solve_wit_4_pure -> rat_line_through_point_perpendicular_partial_solve_wit_4_aux.

Definition rat_line_through_point_perpendicular_partial_solve_wit_5 := 
forall (l_pre: Z) (p_pre: Z) (out_pre: Z) (ws_pre: Z) (lv: rat_line_val) (pv: rat_point_val) (PreH1 : (rat_line_through_point_perpendicular_guard_Z pv lv )) ,
  (rat_point_store_Z p_pre pv )
  **  (rat_line_store_Z l_pre lv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
|--
  “ (rat_line_through_point_perpendicular_guard_Z pv lv ) ”
  &&  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "B") (rlv_B (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "negA") (rat_line_through_point_perpendicular_negA_val_Z (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C") (rat_line_through_point_perpendicular_C_val_Z (pv) (lv)) )
  **  (rat_line_store_undef_Z out_pre )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "C") (rlv_C (lv)) )
  **  (rat_poly_store_Z &((l_pre)  # "rat_line" ->ₛ "A") (rlv_A (lv)) )
  **  (rat_point_store_Z p_pre pv )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Ay") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "Bx") (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
  **  (rat_poly_sub_workspace_result_Z &((ws_pre)  # "rat_line_through_point_perpendicular_workspace" ->ₛ "C_ws") (rat_line_through_point_perpendicular_Ay_val_Z (pv) (lv)) (rat_line_through_point_perpendicular_Bx_val_Z (pv) (lv)) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include rat_line_Strategy_Correct.

Axiom proof_of_rat_point_from_coords_return_wit_1 : rat_point_from_coords_return_wit_1.
Axiom proof_of_rat_point_from_coords_partial_solve_wit_1 : rat_point_from_coords_partial_solve_wit_1.
Axiom proof_of_rat_point_from_coords_partial_solve_wit_2 : rat_point_from_coords_partial_solve_wit_2.
Axiom proof_of_rat_line_from_coeffs_return_wit_1 : rat_line_from_coeffs_return_wit_1.
Axiom proof_of_rat_line_from_coeffs_partial_solve_wit_1 : rat_line_from_coeffs_partial_solve_wit_1.
Axiom proof_of_rat_line_from_coeffs_partial_solve_wit_2 : rat_line_from_coeffs_partial_solve_wit_2.
Axiom proof_of_rat_line_from_coeffs_partial_solve_wit_3 : rat_line_from_coeffs_partial_solve_wit_3.
Axiom proof_of_rat_line_from_points_entail_wit_1 : rat_line_from_points_entail_wit_1.
Axiom proof_of_rat_line_from_points_return_wit_1 : rat_line_from_points_return_wit_1.
Axiom proof_of_rat_line_from_points_partial_solve_wit_1_pure : rat_line_from_points_partial_solve_wit_1_pure.
Axiom proof_of_rat_line_from_points_partial_solve_wit_1 : rat_line_from_points_partial_solve_wit_1.
Axiom proof_of_rat_line_from_points_partial_solve_wit_2_pure : rat_line_from_points_partial_solve_wit_2_pure.
Axiom proof_of_rat_line_from_points_partial_solve_wit_2 : rat_line_from_points_partial_solve_wit_2.
Axiom proof_of_rat_line_from_points_partial_solve_wit_3_pure : rat_line_from_points_partial_solve_wit_3_pure.
Axiom proof_of_rat_line_from_points_partial_solve_wit_3 : rat_line_from_points_partial_solve_wit_3.
Axiom proof_of_rat_line_from_points_partial_solve_wit_4_pure : rat_line_from_points_partial_solve_wit_4_pure.
Axiom proof_of_rat_line_from_points_partial_solve_wit_4 : rat_line_from_points_partial_solve_wit_4.
Axiom proof_of_rat_line_from_points_partial_solve_wit_5_pure : rat_line_from_points_partial_solve_wit_5_pure.
Axiom proof_of_rat_line_from_points_partial_solve_wit_5 : rat_line_from_points_partial_solve_wit_5.
Axiom proof_of_rat_line_from_point_slope_raw_entail_wit_1 : rat_line_from_point_slope_raw_entail_wit_1.
Axiom proof_of_rat_line_from_point_slope_raw_return_wit_1 : rat_line_from_point_slope_raw_return_wit_1.
Axiom proof_of_rat_line_from_point_slope_raw_partial_solve_wit_1 : rat_line_from_point_slope_raw_partial_solve_wit_1.
Axiom proof_of_rat_line_from_point_slope_raw_partial_solve_wit_2 : rat_line_from_point_slope_raw_partial_solve_wit_2.
Axiom proof_of_rat_line_from_point_slope_raw_partial_solve_wit_3_pure : rat_line_from_point_slope_raw_partial_solve_wit_3_pure.
Axiom proof_of_rat_line_from_point_slope_raw_partial_solve_wit_3 : rat_line_from_point_slope_raw_partial_solve_wit_3.
Axiom proof_of_rat_line_from_point_slope_raw_partial_solve_wit_4_pure : rat_line_from_point_slope_raw_partial_solve_wit_4_pure.
Axiom proof_of_rat_line_from_point_slope_raw_partial_solve_wit_4 : rat_line_from_point_slope_raw_partial_solve_wit_4.
Axiom proof_of_rat_line_from_point_slope_entail_wit_1 : rat_line_from_point_slope_entail_wit_1.
Axiom proof_of_rat_line_from_point_slope_return_wit_1 : rat_line_from_point_slope_return_wit_1.
Axiom proof_of_rat_line_from_point_slope_partial_solve_wit_1_pure : rat_line_from_point_slope_partial_solve_wit_1_pure.
Axiom proof_of_rat_line_from_point_slope_partial_solve_wit_1 : rat_line_from_point_slope_partial_solve_wit_1.
Axiom proof_of_rat_line_intersection_entail_wit_1 : rat_line_intersection_entail_wit_1.
Axiom proof_of_rat_line_intersection_entail_wit_2 : rat_line_intersection_entail_wit_2.
Axiom proof_of_rat_line_intersection_entail_wit_3 : rat_line_intersection_entail_wit_3.
Axiom proof_of_rat_line_intersection_entail_wit_4 : rat_line_intersection_entail_wit_4.
Axiom proof_of_rat_line_intersection_entail_wit_5 : rat_line_intersection_entail_wit_5.
Axiom proof_of_rat_line_intersection_return_wit_1 : rat_line_intersection_return_wit_1.
Axiom proof_of_rat_line_intersection_partial_solve_wit_1_pure : rat_line_intersection_partial_solve_wit_1_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_1 : rat_line_intersection_partial_solve_wit_1.
Axiom proof_of_rat_line_intersection_partial_solve_wit_2_pure : rat_line_intersection_partial_solve_wit_2_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_2 : rat_line_intersection_partial_solve_wit_2.
Axiom proof_of_rat_line_intersection_partial_solve_wit_3_pure : rat_line_intersection_partial_solve_wit_3_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_3 : rat_line_intersection_partial_solve_wit_3.
Axiom proof_of_rat_line_intersection_partial_solve_wit_4_pure : rat_line_intersection_partial_solve_wit_4_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_4 : rat_line_intersection_partial_solve_wit_4.
Axiom proof_of_rat_line_intersection_partial_solve_wit_5_pure : rat_line_intersection_partial_solve_wit_5_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_5 : rat_line_intersection_partial_solve_wit_5.
Axiom proof_of_rat_line_intersection_partial_solve_wit_6_pure : rat_line_intersection_partial_solve_wit_6_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_6 : rat_line_intersection_partial_solve_wit_6.
Axiom proof_of_rat_line_intersection_partial_solve_wit_7_pure : rat_line_intersection_partial_solve_wit_7_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_7 : rat_line_intersection_partial_solve_wit_7.
Axiom proof_of_rat_line_intersection_partial_solve_wit_8_pure : rat_line_intersection_partial_solve_wit_8_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_8 : rat_line_intersection_partial_solve_wit_8.
Axiom proof_of_rat_line_intersection_partial_solve_wit_9_pure : rat_line_intersection_partial_solve_wit_9_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_9 : rat_line_intersection_partial_solve_wit_9.
Axiom proof_of_rat_line_intersection_partial_solve_wit_10_pure : rat_line_intersection_partial_solve_wit_10_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_10 : rat_line_intersection_partial_solve_wit_10.
Axiom proof_of_rat_line_intersection_partial_solve_wit_11_pure : rat_line_intersection_partial_solve_wit_11_pure.
Axiom proof_of_rat_line_intersection_partial_solve_wit_11 : rat_line_intersection_partial_solve_wit_11.
Axiom proof_of_rat_point_distance2_entail_wit_1 : rat_point_distance2_entail_wit_1.
Axiom proof_of_rat_point_distance2_entail_wit_2 : rat_point_distance2_entail_wit_2.
Axiom proof_of_rat_point_distance2_return_wit_1 : rat_point_distance2_return_wit_1.
Axiom proof_of_rat_point_distance2_partial_solve_wit_1_pure : rat_point_distance2_partial_solve_wit_1_pure.
Axiom proof_of_rat_point_distance2_partial_solve_wit_1 : rat_point_distance2_partial_solve_wit_1.
Axiom proof_of_rat_point_distance2_partial_solve_wit_2_pure : rat_point_distance2_partial_solve_wit_2_pure.
Axiom proof_of_rat_point_distance2_partial_solve_wit_2 : rat_point_distance2_partial_solve_wit_2.
Axiom proof_of_rat_point_distance2_partial_solve_wit_3_pure : rat_point_distance2_partial_solve_wit_3_pure.
Axiom proof_of_rat_point_distance2_partial_solve_wit_3 : rat_point_distance2_partial_solve_wit_3.
Axiom proof_of_rat_point_distance2_partial_solve_wit_4_pure : rat_point_distance2_partial_solve_wit_4_pure.
Axiom proof_of_rat_point_distance2_partial_solve_wit_4 : rat_point_distance2_partial_solve_wit_4.
Axiom proof_of_rat_point_distance2_partial_solve_wit_5_pure : rat_point_distance2_partial_solve_wit_5_pure.
Axiom proof_of_rat_point_distance2_partial_solve_wit_5 : rat_point_distance2_partial_solve_wit_5.
Axiom proof_of_rat_point_line_distance2_entail_wit_1 : rat_point_line_distance2_entail_wit_1.
Axiom proof_of_rat_point_line_distance2_entail_wit_2 : rat_point_line_distance2_entail_wit_2.
Axiom proof_of_rat_point_line_distance2_entail_wit_3 : rat_point_line_distance2_entail_wit_3.
Axiom proof_of_rat_point_line_distance2_entail_wit_4 : rat_point_line_distance2_entail_wit_4.
Axiom proof_of_rat_point_line_distance2_entail_wit_5 : rat_point_line_distance2_entail_wit_5.
Axiom proof_of_rat_point_line_distance2_return_wit_1 : rat_point_line_distance2_return_wit_1.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_1_pure : rat_point_line_distance2_partial_solve_wit_1_pure.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_1 : rat_point_line_distance2_partial_solve_wit_1.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_2_pure : rat_point_line_distance2_partial_solve_wit_2_pure.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_2 : rat_point_line_distance2_partial_solve_wit_2.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_3_pure : rat_point_line_distance2_partial_solve_wit_3_pure.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_3 : rat_point_line_distance2_partial_solve_wit_3.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_4_pure : rat_point_line_distance2_partial_solve_wit_4_pure.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_4 : rat_point_line_distance2_partial_solve_wit_4.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_5_pure : rat_point_line_distance2_partial_solve_wit_5_pure.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_5 : rat_point_line_distance2_partial_solve_wit_5.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_6_pure : rat_point_line_distance2_partial_solve_wit_6_pure.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_6 : rat_point_line_distance2_partial_solve_wit_6.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_7_pure : rat_point_line_distance2_partial_solve_wit_7_pure.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_7 : rat_point_line_distance2_partial_solve_wit_7.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_8_pure : rat_point_line_distance2_partial_solve_wit_8_pure.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_8 : rat_point_line_distance2_partial_solve_wit_8.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_9_pure : rat_point_line_distance2_partial_solve_wit_9_pure.
Axiom proof_of_rat_point_line_distance2_partial_solve_wit_9 : rat_point_line_distance2_partial_solve_wit_9.
Axiom proof_of_rat_parallel_line_distance2_entail_wit_1 : rat_parallel_line_distance2_entail_wit_1.
Axiom proof_of_rat_parallel_line_distance2_entail_wit_2 : rat_parallel_line_distance2_entail_wit_2.
Axiom proof_of_rat_parallel_line_distance2_entail_wit_3 : rat_parallel_line_distance2_entail_wit_3.
Axiom proof_of_rat_parallel_line_distance2_entail_wit_4 : rat_parallel_line_distance2_entail_wit_4.
Axiom proof_of_rat_parallel_line_distance2_entail_wit_5 : rat_parallel_line_distance2_entail_wit_5.
Axiom proof_of_rat_parallel_line_distance2_entail_wit_6 : rat_parallel_line_distance2_entail_wit_6.
Axiom proof_of_rat_parallel_line_distance2_return_wit_1 : rat_parallel_line_distance2_return_wit_1.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_1_pure : rat_parallel_line_distance2_partial_solve_wit_1_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_1 : rat_parallel_line_distance2_partial_solve_wit_1.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_2_pure : rat_parallel_line_distance2_partial_solve_wit_2_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_2 : rat_parallel_line_distance2_partial_solve_wit_2.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_3_pure : rat_parallel_line_distance2_partial_solve_wit_3_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_3 : rat_parallel_line_distance2_partial_solve_wit_3.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_4_pure : rat_parallel_line_distance2_partial_solve_wit_4_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_4 : rat_parallel_line_distance2_partial_solve_wit_4.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_5_pure : rat_parallel_line_distance2_partial_solve_wit_5_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_5 : rat_parallel_line_distance2_partial_solve_wit_5.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_6_pure : rat_parallel_line_distance2_partial_solve_wit_6_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_6 : rat_parallel_line_distance2_partial_solve_wit_6.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_7_pure : rat_parallel_line_distance2_partial_solve_wit_7_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_7 : rat_parallel_line_distance2_partial_solve_wit_7.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_8_pure : rat_parallel_line_distance2_partial_solve_wit_8_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_8 : rat_parallel_line_distance2_partial_solve_wit_8.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_9_pure : rat_parallel_line_distance2_partial_solve_wit_9_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_9 : rat_parallel_line_distance2_partial_solve_wit_9.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_10_pure : rat_parallel_line_distance2_partial_solve_wit_10_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_10 : rat_parallel_line_distance2_partial_solve_wit_10.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_11_pure : rat_parallel_line_distance2_partial_solve_wit_11_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_11 : rat_parallel_line_distance2_partial_solve_wit_11.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_12_pure : rat_parallel_line_distance2_partial_solve_wit_12_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_12 : rat_parallel_line_distance2_partial_solve_wit_12.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_13_pure : rat_parallel_line_distance2_partial_solve_wit_13_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_13 : rat_parallel_line_distance2_partial_solve_wit_13.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_14_pure : rat_parallel_line_distance2_partial_solve_wit_14_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_14 : rat_parallel_line_distance2_partial_solve_wit_14.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_15_pure : rat_parallel_line_distance2_partial_solve_wit_15_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_15 : rat_parallel_line_distance2_partial_solve_wit_15.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_16_pure : rat_parallel_line_distance2_partial_solve_wit_16_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_16 : rat_parallel_line_distance2_partial_solve_wit_16.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_17_pure : rat_parallel_line_distance2_partial_solve_wit_17_pure.
Axiom proof_of_rat_parallel_line_distance2_partial_solve_wit_17 : rat_parallel_line_distance2_partial_solve_wit_17.
Axiom proof_of_rat_lines_parallel_entail_wit_1 : rat_lines_parallel_entail_wit_1.
Axiom proof_of_rat_lines_parallel_return_wit_1 : rat_lines_parallel_return_wit_1.
Axiom proof_of_rat_lines_parallel_partial_solve_wit_1_pure : rat_lines_parallel_partial_solve_wit_1_pure.
Axiom proof_of_rat_lines_parallel_partial_solve_wit_1 : rat_lines_parallel_partial_solve_wit_1.
Axiom proof_of_rat_lines_parallel_partial_solve_wit_2_pure : rat_lines_parallel_partial_solve_wit_2_pure.
Axiom proof_of_rat_lines_parallel_partial_solve_wit_2 : rat_lines_parallel_partial_solve_wit_2.
Axiom proof_of_rat_lines_parallel_partial_solve_wit_3_pure : rat_lines_parallel_partial_solve_wit_3_pure.
Axiom proof_of_rat_lines_parallel_partial_solve_wit_3 : rat_lines_parallel_partial_solve_wit_3.
Axiom proof_of_rat_lines_perpendicular_entail_wit_1 : rat_lines_perpendicular_entail_wit_1.
Axiom proof_of_rat_lines_perpendicular_return_wit_1 : rat_lines_perpendicular_return_wit_1.
Axiom proof_of_rat_lines_perpendicular_partial_solve_wit_1_pure : rat_lines_perpendicular_partial_solve_wit_1_pure.
Axiom proof_of_rat_lines_perpendicular_partial_solve_wit_1 : rat_lines_perpendicular_partial_solve_wit_1.
Axiom proof_of_rat_lines_perpendicular_partial_solve_wit_2_pure : rat_lines_perpendicular_partial_solve_wit_2_pure.
Axiom proof_of_rat_lines_perpendicular_partial_solve_wit_2 : rat_lines_perpendicular_partial_solve_wit_2.
Axiom proof_of_rat_lines_perpendicular_partial_solve_wit_3_pure : rat_lines_perpendicular_partial_solve_wit_3_pure.
Axiom proof_of_rat_lines_perpendicular_partial_solve_wit_3 : rat_lines_perpendicular_partial_solve_wit_3.
Axiom proof_of_rat_lines_perpendicular_partial_solve_wit_4 : rat_lines_perpendicular_partial_solve_wit_4.
Axiom proof_of_rat_line_through_point_parallel_entail_wit_1 : rat_line_through_point_parallel_entail_wit_1.
Axiom proof_of_rat_line_through_point_parallel_entail_wit_2 : rat_line_through_point_parallel_entail_wit_2.
Axiom proof_of_rat_line_through_point_parallel_entail_wit_3 : rat_line_through_point_parallel_entail_wit_3.
Axiom proof_of_rat_line_through_point_parallel_return_wit_1 : rat_line_through_point_parallel_return_wit_1.
Axiom proof_of_rat_line_through_point_parallel_partial_solve_wit_1_pure : rat_line_through_point_parallel_partial_solve_wit_1_pure.
Axiom proof_of_rat_line_through_point_parallel_partial_solve_wit_1 : rat_line_through_point_parallel_partial_solve_wit_1.
Axiom proof_of_rat_line_through_point_parallel_partial_solve_wit_2_pure : rat_line_through_point_parallel_partial_solve_wit_2_pure.
Axiom proof_of_rat_line_through_point_parallel_partial_solve_wit_2 : rat_line_through_point_parallel_partial_solve_wit_2.
Axiom proof_of_rat_line_through_point_parallel_partial_solve_wit_3_pure : rat_line_through_point_parallel_partial_solve_wit_3_pure.
Axiom proof_of_rat_line_through_point_parallel_partial_solve_wit_3 : rat_line_through_point_parallel_partial_solve_wit_3.
Axiom proof_of_rat_line_through_point_parallel_partial_solve_wit_4_pure : rat_line_through_point_parallel_partial_solve_wit_4_pure.
Axiom proof_of_rat_line_through_point_parallel_partial_solve_wit_4 : rat_line_through_point_parallel_partial_solve_wit_4.
Axiom proof_of_rat_line_through_point_parallel_partial_solve_wit_5 : rat_line_through_point_parallel_partial_solve_wit_5.
Axiom proof_of_rat_line_through_point_perpendicular_entail_wit_1 : rat_line_through_point_perpendicular_entail_wit_1.
Axiom proof_of_rat_line_through_point_perpendicular_entail_wit_2 : rat_line_through_point_perpendicular_entail_wit_2.
Axiom proof_of_rat_line_through_point_perpendicular_return_wit_1 : rat_line_through_point_perpendicular_return_wit_1.
Axiom proof_of_rat_line_through_point_perpendicular_partial_solve_wit_1_pure : rat_line_through_point_perpendicular_partial_solve_wit_1_pure.
Axiom proof_of_rat_line_through_point_perpendicular_partial_solve_wit_1 : rat_line_through_point_perpendicular_partial_solve_wit_1.
Axiom proof_of_rat_line_through_point_perpendicular_partial_solve_wit_2_pure : rat_line_through_point_perpendicular_partial_solve_wit_2_pure.
Axiom proof_of_rat_line_through_point_perpendicular_partial_solve_wit_2 : rat_line_through_point_perpendicular_partial_solve_wit_2.
Axiom proof_of_rat_line_through_point_perpendicular_partial_solve_wit_3_pure : rat_line_through_point_perpendicular_partial_solve_wit_3_pure.
Axiom proof_of_rat_line_through_point_perpendicular_partial_solve_wit_3 : rat_line_through_point_perpendicular_partial_solve_wit_3.
Axiom proof_of_rat_line_through_point_perpendicular_partial_solve_wit_4_pure : rat_line_through_point_perpendicular_partial_solve_wit_4_pure.
Axiom proof_of_rat_line_through_point_perpendicular_partial_solve_wit_4 : rat_line_through_point_perpendicular_partial_solve_wit_4.
Axiom proof_of_rat_line_through_point_perpendicular_partial_solve_wit_5 : rat_line_through_point_perpendicular_partial_solve_wit_5.

End VC_Correct.
