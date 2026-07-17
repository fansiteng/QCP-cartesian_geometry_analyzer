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
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.angle_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_intersection_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
Require Import rat_geo_strategy_goal.
Require Import rat_geo_strategy_proof.

(*----- Function rat_line_make -----*)

(*----- Function line_intersection_impl -----*)

Definition line_intersection_impl_entail_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") <> 0)) (PreH8 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") <> 0)) (PreH12 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") <> 0)) (PreH13 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH17 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH18 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH19 : (line_intersection_dims_ok_Z n m )) (PreH20 : (line_intersection_input_wf_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m )) (PreH21 : (line_intersection_all_int_safe_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) ,
  (rat_point_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_common_ctx_Z ws_pre ws_pre l1_pre l2_pre &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") sub_tmp1 sub_tmp2 &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") l1_pre l2_pre &((l1_pre)  # "rat_line" ->ₛ "A") &((l1_pre)  # "rat_line" ->ₛ "B") &((l1_pre)  # "rat_line" ->ₛ "C") &((l2_pre)  # "rat_line" ->ₛ "A") &((l2_pre)  # "rat_line" ->ₛ "B") &((l2_pre)  # "rat_line" ->ₛ "C") n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") = &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") = &((l1_pre)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "C") = &((l2_pre)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m ) ”
  &&  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_init_frame_Z ws_pre l1_pre l2_pre out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") <> 0)) (PreH8 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") <> 0)) (PreH12 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") <> 0)) (PreH13 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH17 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH18 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH19 : (line_intersection_dims_ok_Z n m )) (PreH20 : (line_intersection_input_wf_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m )) (PreH21 : (line_intersection_all_int_safe_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m ) ” 
  &&  “ (line_intersection_common_ctx_Z ws_pre ws_pre l1_pre l2_pre &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") sub_tmp1 sub_tmp2 &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") l1_pre l2_pre &((l1_pre)  # "rat_line" ->ₛ "A") &((l1_pre)  # "rat_line" ->ₛ "B") &((l1_pre)  # "rat_line" ->ₛ "C") &((l2_pre)  # "rat_line" ->ₛ "A") &((l2_pre)  # "rat_line" ->ₛ "B") &((l2_pre)  # "rat_line" ->ₛ "C") n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
).

Definition line_intersection_impl_entail_wit_1_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") <> 0)) (PreH8 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") <> 0)) (PreH12 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") <> 0)) (PreH13 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH17 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH18 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH19 : (line_intersection_dims_ok_Z n m )) (PreH20 : (line_intersection_input_wf_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m )) (PreH21 : (line_intersection_all_int_safe_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m ) ”
.

Definition line_intersection_impl_entail_wit_1_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") <> 0)) (PreH8 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") <> 0)) (PreH12 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") <> 0)) (PreH13 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH17 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH18 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH19 : (line_intersection_dims_ok_Z n m )) (PreH20 : (line_intersection_input_wf_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m )) (PreH21 : (line_intersection_all_int_safe_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (line_intersection_common_ctx_Z ws_pre ws_pre l1_pre l2_pre &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") sub_tmp1 sub_tmp2 &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") l1_pre l2_pre &((l1_pre)  # "rat_line" ->ₛ "A") &((l1_pre)  # "rat_line" ->ₛ "B") &((l1_pre)  # "rat_line" ->ₛ "C") &((l2_pre)  # "rat_line" ->ₛ "A") &((l2_pre)  # "rat_line" ->ₛ "B") &((l2_pre)  # "rat_line" ->ₛ "C") n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ”
.

Definition line_intersection_impl_entail_wit_1_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") <> 0)) (PreH8 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") <> 0)) (PreH12 : (&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") <> 0)) (PreH13 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH17 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH18 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH19 : (line_intersection_dims_ok_Z n m )) (PreH20 : (line_intersection_input_wf_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den n m )) (PreH21 : (line_intersection_all_int_safe_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
.

Definition line_intersection_impl_entail_wit_2 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (l2_B = &((l2)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (l1_C = &((l1)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m ) ”
  &&  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m ) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (l1_C = &((l1)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (l2_B = &((l2)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ”
  &&  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
).

Definition line_intersection_impl_entail_wit_2_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m ) ”
.

Definition line_intersection_impl_entail_wit_2_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (l1_C <> 0) ”
.

Definition line_intersection_impl_entail_wit_2_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (l2_B <> 0) ”
.

Definition line_intersection_impl_entail_wit_2_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (tmp_mul2 <> 0) ”
.

Definition line_intersection_impl_entail_wit_2_split_goal_5 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (l1_C = &((l1)  # "rat_line" ->ₛ "C")) ”
.

Definition line_intersection_impl_entail_wit_2_split_goal_6 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (l2_B = &((l2)  # "rat_line" ->ₛ "B")) ”
.

Definition line_intersection_impl_entail_wit_2_split_goal_7 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ”
.

Definition line_intersection_impl_entail_wit_2_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lc2_num lc2_den (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (l2_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
.

Definition line_intersection_impl_entail_wit_3 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre")) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (tmp_x_pre <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
  &&  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (poly_frac_sub_call_frame_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") ws_sub_tmp1 ws_sub_tmp2 tmp_mul1 tmp_mul2 tmp_x_pre_num tmp_x_pre_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_x_pre <> 0) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre")) ”
  &&  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
).

Definition line_intersection_impl_entail_wit_3_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_intersection_impl_entail_wit_3_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  “ (sub_tmp2 <> 0) ”
.

Definition line_intersection_impl_entail_wit_3_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  “ (sub_tmp1 <> 0) ”
.

Definition line_intersection_impl_entail_wit_3_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  “ (tmp_mul1 <> 0) ”
.

Definition line_intersection_impl_entail_wit_3_split_goal_5 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  “ (tmp_x_pre <> 0) ”
.

Definition line_intersection_impl_entail_wit_3_split_goal_6 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ”
.

Definition line_intersection_impl_entail_wit_3_split_goal_7 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  “ (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre")) ”
.

Definition line_intersection_impl_entail_wit_3_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lb2_num lb2_den lc1_num lc1_den (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (l1_C <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1_2 ws_sub_tmp2_2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
|--
  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
.

Definition line_intersection_impl_entail_wit_4 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_x_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (l1_C = &((l1)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (l2_A = &((l2)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m ) ”
  &&  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_x_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m ) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (l2_A = &((l2)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (l1_C = &((l1)  # "rat_line" ->ₛ "C")) ”
  &&  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
).

Definition line_intersection_impl_entail_wit_4_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_x_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m ) ”
.

Definition line_intersection_impl_entail_wit_4_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_x_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (l2_A <> 0) ”
.

Definition line_intersection_impl_entail_wit_4_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_x_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (l1_C <> 0) ”
.

Definition line_intersection_impl_entail_wit_4_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_x_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (l2_A = &((l2)  # "rat_line" ->ₛ "A")) ”
.

Definition line_intersection_impl_entail_wit_4_split_goal_5 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_x_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (l1_C = &((l1)  # "rat_line" ->ₛ "C")) ”
.

Definition line_intersection_impl_entail_wit_4_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_x_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lb1_den) (lc2_den))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lc2_num))) ((poly_frac_mul_den_Z (lb2_den) (lc1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb2_num) (lc1_num))) ((poly_frac_mul_den_Z (lb1_den) (lc2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
.

Definition line_intersection_impl_entail_wit_5 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (l2_C = &((l2)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (l1_A = &((l1)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_C <> 0) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m ) ”
  &&  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m ) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (l2_C <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (l1_A = &((l1)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (l2_C = &((l2)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ”
  &&  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
).

Definition line_intersection_impl_entail_wit_5_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m ) ”
.

Definition line_intersection_impl_entail_wit_5_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (l1_A <> 0) ”
.

Definition line_intersection_impl_entail_wit_5_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (l2_C <> 0) ”
.

Definition line_intersection_impl_entail_wit_5_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (tmp_mul2 <> 0) ”
.

Definition line_intersection_impl_entail_wit_5_split_goal_5 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (l1_A = &((l1)  # "rat_line" ->ₛ "A")) ”
.

Definition line_intersection_impl_entail_wit_5_split_goal_6 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (l2_C = &((l2)  # "rat_line" ->ₛ "C")) ”
.

Definition line_intersection_impl_entail_wit_5_split_goal_7 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ”
.

Definition line_intersection_impl_entail_wit_5_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc1_num lc1_den la2_num la2_den (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (l2_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
.

Definition line_intersection_impl_entail_wit_6 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre")) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (tmp_y_pre <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
  &&  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (poly_frac_sub_call_frame_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") ws_sub_tmp1 ws_sub_tmp2 tmp_mul1 tmp_mul2 tmp_y_pre_num tmp_y_pre_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (line_intersection_xpre_rest_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_y_pre <> 0) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre")) ”
  &&  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
).

Definition line_intersection_impl_entail_wit_6_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_intersection_impl_entail_wit_6_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  “ (sub_tmp2 <> 0) ”
.

Definition line_intersection_impl_entail_wit_6_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  “ (sub_tmp1 <> 0) ”
.

Definition line_intersection_impl_entail_wit_6_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  “ (tmp_mul1 <> 0) ”
.

Definition line_intersection_impl_entail_wit_6_split_goal_5 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  “ (tmp_y_pre <> 0) ”
.

Definition line_intersection_impl_entail_wit_6_split_goal_6 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ”
.

Definition line_intersection_impl_entail_wit_6_split_goal_7 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  “ (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre")) ”
.

Definition line_intersection_impl_entail_wit_6_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_mul_spec_R lc2_num lc2_den la1_num la1_den (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (l1_A <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
|--
  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
.

Definition line_intersection_impl_entail_wit_7 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_y_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  EX (ws_sub_tmp2: Z)  (ws_sub_tmp1: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (l1_A = &((l1)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (l2_B = &((l2)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ”
  &&  (line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_y_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (l2_B = &((l2)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (l1_A = &((l1)  # "rat_line" ->ₛ "A")) ”
  &&  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
).

Definition line_intersection_impl_entail_wit_7_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_y_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ”
.

Definition line_intersection_impl_entail_wit_7_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_y_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (l2_B <> 0) ”
.

Definition line_intersection_impl_entail_wit_7_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_y_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (l1_A <> 0) ”
.

Definition line_intersection_impl_entail_wit_7_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_y_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (l2_B = &((l2)  # "rat_line" ->ₛ "B")) ”
.

Definition line_intersection_impl_entail_wit_7_split_goal_5 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_y_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  “ (l1_A = &((l1)  # "rat_line" ->ₛ "A")) ”
.

Definition line_intersection_impl_entail_wit_7_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_y_pre <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (lc1_den) (la2_den))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc1_num) (la2_num))) ((poly_frac_mul_den_Z (lc2_den) (la1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lc2_num) (la1_num))) ((poly_frac_mul_den_Z (lc1_den) (la2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
|--
  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
.

Definition line_intersection_impl_entail_wit_8 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  EX (ws_sub_tmp2: Z)  (ws_sub_tmp1: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (l2_A = &((l2)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (l1_B = &((l1)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (l1_B <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ”
  &&  (line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ” 
  &&  “ (l1_B <> 0) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (l1_B = &((l1)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (l2_A = &((l2)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ”
  &&  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
).

Definition line_intersection_impl_entail_wit_8_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ”
.

Definition line_intersection_impl_entail_wit_8_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (l1_B <> 0) ”
.

Definition line_intersection_impl_entail_wit_8_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (l2_A <> 0) ”
.

Definition line_intersection_impl_entail_wit_8_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (tmp_mul2 <> 0) ”
.

Definition line_intersection_impl_entail_wit_8_split_goal_5 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (l1_B = &((l1)  # "rat_line" ->ₛ "B")) ”
.

Definition line_intersection_impl_entail_wit_8_split_goal_6 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (l2_A = &((l2)  # "rat_line" ->ₛ "A")) ”
.

Definition line_intersection_impl_entail_wit_8_split_goal_7 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ”
.

Definition line_intersection_impl_entail_wit_8_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (l2_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
|--
  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
.

Definition line_intersection_impl_entail_wit_9 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det")) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
  &&  (line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (poly_frac_sub_call_frame_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") ws_sub_tmp1 ws_sub_tmp2 tmp_mul1 tmp_mul2 tmp_det_num tmp_det_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den old_tmp_det_num_deg old_tmp_det_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det")) ”
  &&  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
).

Definition line_intersection_impl_entail_wit_9_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_intersection_impl_entail_wit_9_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (sub_tmp2 <> 0) ”
.

Definition line_intersection_impl_entail_wit_9_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (sub_tmp1 <> 0) ”
.

Definition line_intersection_impl_entail_wit_9_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (tmp_mul1 <> 0) ”
.

Definition line_intersection_impl_entail_wit_9_split_goal_5 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (tmp_det <> 0) ”
.

Definition line_intersection_impl_entail_wit_9_split_goal_6 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ”
.

Definition line_intersection_impl_entail_wit_9_split_goal_7 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det")) ”
.

Definition line_intersection_impl_entail_wit_9_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH6 : (tmp_mul2 <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (l1_B <> 0)) (PreH9 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
.

Definition line_intersection_impl_entail_wit_10 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_det <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (out_x = &((out)  # "rat_point" ->ₛ "x")) ” 
  &&  “ (out_x <> 0) ” 
  &&  “ (tmp_x_pre <> 0) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ”
  &&  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_xdiv_frame_Z out_x tmp_x_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_det <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ” 
  &&  “ (tmp_x_pre <> 0) ” 
  &&  “ (out_x <> 0) ” 
  &&  “ (out_x = &((out)  # "rat_point" ->ₛ "x")) ”
  &&  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z out_x out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
).

Definition line_intersection_impl_entail_wit_10_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_det <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ”
.

Definition line_intersection_impl_entail_wit_10_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_det <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (tmp_x_pre <> 0) ”
.

Definition line_intersection_impl_entail_wit_10_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_det <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (out_x <> 0) ”
.

Definition line_intersection_impl_entail_wit_10_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_det <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  “ (out_x = &((out)  # "rat_point" ->ₛ "x")) ”
.

Definition line_intersection_impl_entail_wit_10_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det"))) (PreH4 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH5 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH6 : (tmp_det <> 0)) (PreH7 : (tmp_mul1 <> 0)) (PreH8 : (tmp_mul2 <> 0)) (PreH9 : (sub_tmp1 <> 0)) (PreH10 : (sub_tmp2 <> 0)) (PreH11 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
|--
  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z out_x out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
.

Definition line_intersection_impl_entail_wit_11 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_div_spec_R (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (out_x = &((out)  # "rat_point" ->ₛ "x"))) (PreH4 : (out_x <> 0)) (PreH5 : (tmp_x_pre <> 0)) (PreH6 : (tmp_det <> 0)) (PreH7 : (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  (rat_poly_store_Z out_x out_x_num out_x_den (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (out_y = &((out)  # "rat_point" ->ₛ "y")) ” 
  &&  “ (out_y <> 0) ” 
  &&  “ (tmp_y_pre <> 0) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ”
  &&  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_ydiv_frame_Z out_y tmp_y_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_div_spec_R (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (out_x = &((out)  # "rat_point" ->ₛ "x"))) (PreH4 : (out_x <> 0)) (PreH5 : (tmp_x_pre <> 0)) (PreH6 : (tmp_det <> 0)) (PreH7 : (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  (rat_poly_store_Z out_x out_x_num out_x_den (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
|--
  “ (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ” 
  &&  “ (tmp_y_pre <> 0) ” 
  &&  “ (out_y <> 0) ” 
  &&  “ (out_y = &((out)  # "rat_point" ->ₛ "y")) ”
  &&  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z tmp_y_pre tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z out_y out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
).

Definition line_intersection_impl_entail_wit_11_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_div_spec_R (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (out_x = &((out)  # "rat_point" ->ₛ "x"))) (PreH4 : (out_x <> 0)) (PreH5 : (tmp_x_pre <> 0)) (PreH6 : (tmp_det <> 0)) (PreH7 : (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  (rat_poly_store_Z out_x out_x_num out_x_den (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
|--
  “ (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ”
.

Definition line_intersection_impl_entail_wit_11_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_div_spec_R (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (out_x = &((out)  # "rat_point" ->ₛ "x"))) (PreH4 : (out_x <> 0)) (PreH5 : (tmp_x_pre <> 0)) (PreH6 : (tmp_det <> 0)) (PreH7 : (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  (rat_poly_store_Z out_x out_x_num out_x_den (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
|--
  “ (tmp_y_pre <> 0) ”
.

Definition line_intersection_impl_entail_wit_11_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_div_spec_R (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (out_x = &((out)  # "rat_point" ->ₛ "x"))) (PreH4 : (out_x <> 0)) (PreH5 : (tmp_x_pre <> 0)) (PreH6 : (tmp_det <> 0)) (PreH7 : (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  (rat_poly_store_Z out_x out_x_num out_x_den (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
|--
  “ (out_y <> 0) ”
.

Definition line_intersection_impl_entail_wit_11_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_div_spec_R (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (out_x = &((out)  # "rat_point" ->ₛ "x"))) (PreH4 : (out_x <> 0)) (PreH5 : (tmp_x_pre <> 0)) (PreH6 : (tmp_det <> 0)) (PreH7 : (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  (rat_poly_store_Z out_x out_x_num out_x_den (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
|--
  “ (out_y = &((out)  # "rat_point" ->ₛ "y")) ”
.

Definition line_intersection_impl_entail_wit_11_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_div_spec_R (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (out_x = &((out)  # "rat_point" ->ₛ "x"))) (PreH4 : (out_x <> 0)) (PreH5 : (tmp_x_pre <> 0)) (PreH6 : (tmp_det <> 0)) (PreH7 : (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  (rat_poly_store_Z out_x out_x_num out_x_den (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) (poly_frac_div_num_Z ((line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
|--
  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z tmp_y_pre tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z out_y out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
.

Definition line_intersection_impl_entail_wit_12 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_div_spec_R (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (poly_frac_div_num_Z ((line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (out_y = &((out)  # "rat_point" ->ₛ "y"))) (PreH4 : (out_y <> 0)) (PreH5 : (tmp_y_pre <> 0)) (PreH6 : (tmp_det <> 0)) (PreH7 : (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  (rat_poly_store_Z out_y out_y_num out_y_den (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) (poly_frac_div_num_Z ((line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )
  **  (rat_poly_store_Z tmp_y_pre tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (line_intersection_result_ok_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) ) ”
  &&  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_result_frame_Z ws_pre l1_pre l2_pre out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2_2: Z) (ws_sub_tmp1_2: Z) (PreH1 : (poly_frac_div_spec_R (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (poly_frac_div_num_Z ((line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )) (PreH2 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH3 : (out_y = &((out)  # "rat_point" ->ₛ "y"))) (PreH4 : (out_y <> 0)) (PreH5 : (tmp_y_pre <> 0)) (PreH6 : (tmp_det <> 0)) (PreH7 : (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  (rat_poly_store_Z out_y out_y_num out_y_den (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) (poly_frac_div_num_Z ((line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den))) ((line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) (poly_frac_div_den_Z ((line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den))) ((line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)))) )
  **  (rat_poly_store_Z tmp_y_pre tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
|--
  EX (ws_sub_tmp1: Z)  (ws_sub_tmp2: Z) ,
  “ (ws = ws_pre) ” 
  &&  “ (l1 = l1_pre) ” 
  &&  “ (l2 = l2_pre) ” 
  &&  “ (line_intersection_result_ok_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) ) ”
  &&  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (line_intersection_y_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
).

Definition line_intersection_impl_return_wit_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_result_ok_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )) ,
  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_result_frame_Z ws_pre l1_pre l2_pre out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  EX (v_2: Z)  (v: Z) ,
  “ (line_intersection_result_ok_Z la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) ) ”
  &&  (rat_point_store_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "out") out_x_num out_x_den out_y_num out_y_den (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_y_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> v)
  **  ((&((ws_pre)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full v_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
.

Definition line_intersection_impl_partial_solve_wit_1_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH3 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (tmp_mul1 <> 0)) (PreH6 : (l1_B <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_B <> 0) ” 
  &&  “ (l2_C <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m ) ”
.

Definition line_intersection_impl_partial_solve_wit_1_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH3 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH4 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH5 : (tmp_mul1 <> 0)) (PreH6 : (l1_B <> 0)) (PreH7 : (l2_C <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m )) ,
  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_B <> 0) ” 
  &&  “ (l2_C <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (l1_B = &((l1)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (l2_C = &((l2)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_B <> 0) ” 
  &&  “ (l2_C <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lc2_num lc2_den n m ) ”
  &&  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
.

Definition line_intersection_impl_partial_solve_wit_1 := line_intersection_impl_partial_solve_wit_1_pure -> line_intersection_impl_partial_solve_wit_1_aux.

Definition line_intersection_impl_partial_solve_wit_2_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH3 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (tmp_mul2 <> 0)) (PreH6 : (l2_B <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m ) ”
.

Definition line_intersection_impl_partial_solve_wit_2_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH3 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH4 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH5 : (tmp_mul2 <> 0)) (PreH6 : (l2_B <> 0)) (PreH7 : (l1_C <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m )) ,
  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (l2_B = &((l2)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (l1_C = &((l1)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb2_num lb2_den lc1_num lc1_den n m ) ”
  &&  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_init_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
.

Definition line_intersection_impl_partial_solve_wit_2 := line_intersection_impl_partial_solve_wit_2_pure -> line_intersection_impl_partial_solve_wit_2_aux.

Definition line_intersection_impl_partial_solve_wit_3_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH5 : (tmp_x_pre <> 0)) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (tmp_mul2 <> 0)) (PreH8 : (sub_tmp1 <> 0)) (PreH9 : (sub_tmp2 <> 0)) (PreH10 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (poly_frac_sub_call_frame_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") ws_sub_tmp1 ws_sub_tmp2 tmp_mul1 tmp_mul2 tmp_x_pre_num tmp_x_pre_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_intersection_impl_partial_solve_wit_3_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (old_tmp_x_pre_den_deg: Z) (old_tmp_x_pre_num_deg: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre"))) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH5 : (tmp_x_pre <> 0)) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (tmp_mul2 <> 0)) (PreH8 : (sub_tmp1 <> 0)) (PreH9 : (sub_tmp2 <> 0)) (PreH10 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (poly_frac_sub_call_frame_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") ws_sub_tmp1 ws_sub_tmp2 tmp_mul1 tmp_mul2 tmp_x_pre_num tmp_x_pre_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_x_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre")) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (tmp_x_pre <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
  &&  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den old_tmp_x_pre_num_deg old_tmp_x_pre_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lc2_num)) (poly_frac_mul_den_Z (lb1_den) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb2_num) (lc1_num)) (poly_frac_mul_den_Z (lb2_den) (lc1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
.

Definition line_intersection_impl_partial_solve_wit_3 := line_intersection_impl_partial_solve_wit_3_pure -> line_intersection_impl_partial_solve_wit_3_aux.

Definition line_intersection_impl_partial_solve_wit_4_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH3 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (tmp_mul1 <> 0)) (PreH6 : (l1_C <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m ) ”
.

Definition line_intersection_impl_partial_solve_wit_4_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH3 : (l1_C = &((l1)  # "rat_line" ->ₛ "C"))) (PreH4 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH5 : (tmp_mul1 <> 0)) (PreH6 : (l1_C <> 0)) (PreH7 : (l2_A <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m )) ,
  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (l1_C = &((l1)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (l2_A = &((l2)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_C <> 0) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lc1_num lc1_den la2_num la2_den n m ) ”
  &&  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z l1_C c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
.

Definition line_intersection_impl_partial_solve_wit_4 := line_intersection_impl_partial_solve_wit_4_pure -> line_intersection_impl_partial_solve_wit_4_aux.

Definition line_intersection_impl_partial_solve_wit_5_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH3 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (tmp_mul2 <> 0)) (PreH6 : (l2_C <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_C <> 0) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m ) ”
.

Definition line_intersection_impl_partial_solve_wit_5_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH3 : (l2_C = &((l2)  # "rat_line" ->ₛ "C"))) (PreH4 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH5 : (tmp_mul2 <> 0)) (PreH6 : (l2_C <> 0)) (PreH7 : (l1_A <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m )) ,
  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_xpre_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_C <> 0) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (l2_C = &((l2)  # "rat_line" ->ₛ "C")) ” 
  &&  “ (l1_A = &((l1)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_C <> 0) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lc2_num lc2_den la1_num la1_den n m ) ”
  &&  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z l2_C c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
.

Definition line_intersection_impl_partial_solve_wit_5 := line_intersection_impl_partial_solve_wit_5_pure -> line_intersection_impl_partial_solve_wit_5_aux.

Definition line_intersection_impl_partial_solve_wit_6_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH5 : (tmp_y_pre <> 0)) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (tmp_mul2 <> 0)) (PreH8 : (sub_tmp1 <> 0)) (PreH9 : (sub_tmp2 <> 0)) (PreH10 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (poly_frac_sub_call_frame_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") ws_sub_tmp1 ws_sub_tmp2 tmp_mul1 tmp_mul2 tmp_y_pre_num tmp_y_pre_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (line_intersection_xpre_rest_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_intersection_impl_partial_solve_wit_6_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (old_tmp_y_pre_den_deg: Z) (old_tmp_y_pre_num_deg: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre"))) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH5 : (tmp_y_pre <> 0)) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (tmp_mul2 <> 0)) (PreH8 : (sub_tmp1 <> 0)) (PreH9 : (sub_tmp2 <> 0)) (PreH10 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (poly_frac_sub_call_frame_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") ws_sub_tmp1 ws_sub_tmp2 tmp_mul1 tmp_mul2 tmp_y_pre_num tmp_y_pre_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (line_intersection_xpre_rest_frame_Z ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg old_tmp_det_num_deg old_tmp_det_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_y_pre = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre")) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (tmp_y_pre <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
  &&  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den old_tmp_y_pre_num_deg old_tmp_y_pre_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc1_num) (la2_num)) (poly_frac_mul_den_Z (lc1_den) (la2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lc2_num) (la1_num)) (poly_frac_mul_den_Z (lc2_den) (la1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
.

Definition line_intersection_impl_partial_solve_wit_6 := line_intersection_impl_partial_solve_wit_6_pure -> line_intersection_impl_partial_solve_wit_6_aux.

Definition line_intersection_impl_partial_solve_wit_7_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH3 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (tmp_mul1 <> 0)) (PreH6 : (l1_A <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  (line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ”
.

Definition line_intersection_impl_partial_solve_wit_7_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH3 : (l1_A = &((l1)  # "rat_line" ->ₛ "A"))) (PreH4 : (l2_B = &((l2)  # "rat_line" ->ₛ "B"))) (PreH5 : (tmp_mul1 <> 0)) (PreH6 : (l1_A <> 0)) (PreH7 : (l2_B <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m )) ,
  (line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (l1_A = &((l1)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (l2_B = &((l2)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (l1_A <> 0) ” 
  &&  “ (l2_B <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ”
  &&  (rat_poly_store_undef_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z l1_A a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z l2_B b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
.

Definition line_intersection_impl_partial_solve_wit_7 := line_intersection_impl_partial_solve_wit_7_pure -> line_intersection_impl_partial_solve_wit_7_aux.

Definition line_intersection_impl_partial_solve_wit_8_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH3 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (tmp_mul2 <> 0)) (PreH6 : (l2_A <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  (line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (l1_B <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ”
.

Definition line_intersection_impl_partial_solve_wit_8_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH3 : (l2_A = &((l2)  # "rat_line" ->ₛ "A"))) (PreH4 : (l1_B = &((l1)  # "rat_line" ->ₛ "B"))) (PreH5 : (tmp_mul2 <> 0)) (PreH6 : (l2_A <> 0)) (PreH7 : (l1_B <> 0)) (PreH8 : (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m )) ,
  (line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (l1_B <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (l2_A = &((l2)  # "rat_line" ->ₛ "A")) ” 
  &&  “ (l1_B = &((l1)  # "rat_line" ->ₛ "B")) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (l2_A <> 0) ” 
  &&  “ (l1_B <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ”
  &&  (rat_poly_store_undef_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z l2_A a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z l1_B b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
.

Definition line_intersection_impl_partial_solve_wit_8 := line_intersection_impl_partial_solve_wit_8_pure -> line_intersection_impl_partial_solve_wit_8_aux.

Definition line_intersection_impl_partial_solve_wit_9_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det"))) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH5 : (tmp_det <> 0)) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (tmp_mul2 <> 0)) (PreH8 : (sub_tmp1 <> 0)) (PreH9 : (sub_tmp2 <> 0)) (PreH10 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  (line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (poly_frac_sub_call_frame_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") ws_sub_tmp1 ws_sub_tmp2 tmp_mul1 tmp_mul2 tmp_det_num tmp_det_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den old_tmp_det_num_deg old_tmp_det_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_intersection_impl_partial_solve_wit_9_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_det_den_deg: Z) (old_tmp_det_num_deg: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det"))) (PreH3 : (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1"))) (PreH4 : (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2"))) (PreH5 : (tmp_det <> 0)) (PreH6 : (tmp_mul1 <> 0)) (PreH7 : (tmp_mul2 <> 0)) (PreH8 : (sub_tmp1 <> 0)) (PreH9 : (sub_tmp2 <> 0)) (PreH10 : (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) ,
  (line_intersection_ypre_frame_Z ws out_x_num out_x_den out_y_num out_y_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg old_tmp_det_num_deg old_tmp_det_den_deg n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (poly_frac_sub_call_frame_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") ws_sub_tmp1 ws_sub_tmp2 tmp_mul1 tmp_mul2 tmp_det_num tmp_det_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den old_tmp_det_num_deg old_tmp_det_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_line_store_Z l1 a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2 a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (tmp_det = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det")) ” 
  &&  “ (tmp_mul1 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1")) ” 
  &&  “ (tmp_mul2 = &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2")) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (tmp_mul1 <> 0) ” 
  &&  “ (tmp_mul2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
  &&  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_det") tmp_det_num tmp_det_den old_tmp_det_num_deg old_tmp_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_mul1 tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z tmp_mul2 tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
.

Definition line_intersection_impl_partial_solve_wit_9 := line_intersection_impl_partial_solve_wit_9_pure -> line_intersection_impl_partial_solve_wit_9_aux.

Definition line_intersection_impl_partial_solve_wit_10_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (out_x = &((out)  # "rat_point" ->ₛ "x"))) (PreH3 : (out_x <> 0)) (PreH4 : (tmp_x_pre <> 0)) (PreH5 : (tmp_det <> 0)) (PreH6 : (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_xdiv_frame_Z out_x tmp_x_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (out_x <> 0) ” 
  &&  “ (tmp_x_pre <> 0) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ”
.

Definition line_intersection_impl_partial_solve_wit_10_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (old_out_x_den_deg: Z) (old_out_x_num_deg: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (out_x = &((out)  # "rat_point" ->ₛ "x"))) (PreH3 : (out_x <> 0)) (PreH4 : (tmp_x_pre <> 0)) (PreH5 : (tmp_det <> 0)) (PreH6 : (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_xdiv_frame_Z out_x tmp_x_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_x_num_deg old_out_x_den_deg old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (out_x <> 0) ” 
  &&  “ (tmp_x_pre <> 0) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (out_x = &((out)  # "rat_point" ->ₛ "x")) ” 
  &&  “ (out_x <> 0) ” 
  &&  “ (tmp_x_pre <> 0) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ”
  &&  (rat_poly_store_undef_Z out_x out_x_num out_x_den old_out_x_num_deg old_out_x_den_deg (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_x_pre tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_x_pre_num_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_x_pre_den_Z (lb1_num) (lb1_den) (lc1_num) (lc1_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_y_pre") tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "y") out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
.

Definition line_intersection_impl_partial_solve_wit_10 := line_intersection_impl_partial_solve_wit_10_pure -> line_intersection_impl_partial_solve_wit_10_aux.

Definition line_intersection_impl_partial_solve_wit_11_pure := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (out_y = &((out)  # "rat_point" ->ₛ "y"))) (PreH3 : (out_y <> 0)) (PreH4 : (tmp_y_pre <> 0)) (PreH5 : (tmp_det <> 0)) (PreH6 : (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  ((( &( "l2_C" ) )) # Ptr  |-> l2_C)
  **  ((( &( "l2_B" ) )) # Ptr  |-> l2_B)
  **  ((( &( "l2_A" ) )) # Ptr  |-> l2_A)
  **  ((( &( "l1_C" ) )) # Ptr  |-> l1_C)
  **  ((( &( "l1_B" ) )) # Ptr  |-> l1_B)
  **  ((( &( "l1_A" ) )) # Ptr  |-> l1_A)
  **  ((( &( "l2" ) )) # Ptr  |-> l2)
  **  ((( &( "l1" ) )) # Ptr  |-> l1)
  **  ((( &( "out_y" ) )) # Ptr  |-> out_y)
  **  ((( &( "out_x" ) )) # Ptr  |-> out_x)
  **  ((( &( "tmp_det" ) )) # Ptr  |-> tmp_det)
  **  ((( &( "tmp_y_pre" ) )) # Ptr  |-> tmp_y_pre)
  **  ((( &( "tmp_x_pre" ) )) # Ptr  |-> tmp_x_pre)
  **  ((( &( "tmp_mul2" ) )) # Ptr  |-> tmp_mul2)
  **  ((( &( "tmp_mul1" ) )) # Ptr  |-> tmp_mul1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_ydiv_frame_Z out_y tmp_y_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (out_y <> 0) ” 
  &&  “ (tmp_y_pre <> 0) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ”
.

Definition line_intersection_impl_partial_solve_wit_11_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (tmp_det_den: Z) (tmp_det_num: Z) (tmp_y_pre_den: Z) (tmp_y_pre_num: Z) (tmp_x_pre_den: Z) (tmp_x_pre_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_y_den_deg: Z) (old_out_y_num_deg: Z) (out_y_den: Z) (out_y_num: Z) (out_x_den: Z) (out_x_num: Z) (l2_C: Z) (l2_B: Z) (l2_A: Z) (l1_C: Z) (l1_B: Z) (l1_A: Z) (l2: Z) (l1: Z) (out_y: Z) (out_x: Z) (tmp_det: Z) (tmp_y_pre: Z) (tmp_x_pre: Z) (tmp_mul2: Z) (tmp_mul1: Z) (out: Z) (ws: Z) (ws_sub_tmp2: Z) (ws_sub_tmp1: Z) (PreH1 : (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )) (PreH2 : (out_y = &((out)  # "rat_point" ->ₛ "y"))) (PreH3 : (out_y <> 0)) (PreH4 : (tmp_y_pre <> 0)) (PreH5 : (tmp_det <> 0)) (PreH6 : (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )) ,
  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  (line_intersection_ydiv_frame_Z out_y tmp_y_pre tmp_det ws l1 l2 out_x_num out_x_den out_y_num out_y_den tmp_mul1_num tmp_mul1_den tmp_mul2_num tmp_mul2_den tmp_x_pre_num tmp_x_pre_den tmp_y_pre_num tmp_y_pre_den tmp_det_num tmp_det_den ws_sub_tmp1 ws_sub_tmp2 old_out_y_num_deg old_out_y_den_deg a1_num a1_den b1_num b1_den c1_num c1_den a2_num a2_den b2_num b2_den c2_num c2_den n m (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (out_y <> 0) ” 
  &&  “ (tmp_y_pre <> 0) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ” 
  &&  “ (line_intersection_common_ctx_Z ws ws_pre l1_pre l2_pre out tmp_mul1 tmp_mul2 tmp_x_pre tmp_y_pre tmp_det sub_tmp1 sub_tmp2 out_x out_y l1 l2 l1_A l1_B l1_C l2_A l2_B l2_C n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den la2_num la2_den lb2_num lb2_den lc2_num lc2_den ) ” 
  &&  “ (out_y = &((out)  # "rat_point" ->ₛ "y")) ” 
  &&  “ (out_y <> 0) ” 
  &&  “ (tmp_y_pre <> 0) ” 
  &&  “ (tmp_det <> 0) ” 
  &&  “ (poly_frac_div_call_ready_Z (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) ) ”
  &&  (rat_poly_store_undef_Z out_y out_y_num out_y_den old_out_y_num_deg old_out_y_den_deg (((((2 * n ) + (2 * m ) ) - 3 ) + ((4 * m ) - 3 ) ) - 1 ) ((((4 * m ) - 3 ) + (((2 * n ) + (2 * m ) ) - 3 ) ) - 1 ) )
  **  (rat_poly_store_Z tmp_y_pre tmp_y_pre_num tmp_y_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_y_pre_num_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) (line_y_pre_den_Z (la1_num) (la1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lc2_num) (lc2_den)) )
  **  (rat_poly_store_Z tmp_det tmp_det_num tmp_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "tmp_x_pre") tmp_x_pre_num tmp_x_pre_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((ws)  # "rat_line_intersection_workspace" ->ₛ "out" .ₛ "x") out_x_num out_x_den (((2 * n ) + (6 * m ) ) - 7 ) (((2 * n ) + (6 * m ) ) - 7 ) (line_intersection_x_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) (line_intersection_x_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (lc1_num) (lc1_den) (la2_num) (la2_den) (lb2_num) (lb2_den) (lc2_num) (lc2_den)) )
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  ((&((ws)  # "rat_line_intersection_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
.

Definition line_intersection_impl_partial_solve_wit_11 := line_intersection_impl_partial_solve_wit_11_pure -> line_intersection_impl_partial_solve_wit_11_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include rat_geo_Strategy_Correct.

Axiom proof_of_line_intersection_impl_entail_wit_1 : line_intersection_impl_entail_wit_1.
Axiom proof_of_line_intersection_impl_entail_wit_2 : line_intersection_impl_entail_wit_2.
Axiom proof_of_line_intersection_impl_entail_wit_3 : line_intersection_impl_entail_wit_3.
Axiom proof_of_line_intersection_impl_entail_wit_4 : line_intersection_impl_entail_wit_4.
Axiom proof_of_line_intersection_impl_entail_wit_5 : line_intersection_impl_entail_wit_5.
Axiom proof_of_line_intersection_impl_entail_wit_6 : line_intersection_impl_entail_wit_6.
Axiom proof_of_line_intersection_impl_entail_wit_7 : line_intersection_impl_entail_wit_7.
Axiom proof_of_line_intersection_impl_entail_wit_8 : line_intersection_impl_entail_wit_8.
Axiom proof_of_line_intersection_impl_entail_wit_9 : line_intersection_impl_entail_wit_9.
Axiom proof_of_line_intersection_impl_entail_wit_10 : line_intersection_impl_entail_wit_10.
Axiom proof_of_line_intersection_impl_entail_wit_11 : line_intersection_impl_entail_wit_11.
Axiom proof_of_line_intersection_impl_entail_wit_12 : line_intersection_impl_entail_wit_12.
Axiom proof_of_line_intersection_impl_return_wit_1 : line_intersection_impl_return_wit_1.
Axiom proof_of_line_intersection_impl_partial_solve_wit_1_pure : line_intersection_impl_partial_solve_wit_1_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_1 : line_intersection_impl_partial_solve_wit_1.
Axiom proof_of_line_intersection_impl_partial_solve_wit_2_pure : line_intersection_impl_partial_solve_wit_2_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_2 : line_intersection_impl_partial_solve_wit_2.
Axiom proof_of_line_intersection_impl_partial_solve_wit_3_pure : line_intersection_impl_partial_solve_wit_3_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_3 : line_intersection_impl_partial_solve_wit_3.
Axiom proof_of_line_intersection_impl_partial_solve_wit_4_pure : line_intersection_impl_partial_solve_wit_4_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_4 : line_intersection_impl_partial_solve_wit_4.
Axiom proof_of_line_intersection_impl_partial_solve_wit_5_pure : line_intersection_impl_partial_solve_wit_5_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_5 : line_intersection_impl_partial_solve_wit_5.
Axiom proof_of_line_intersection_impl_partial_solve_wit_6_pure : line_intersection_impl_partial_solve_wit_6_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_6 : line_intersection_impl_partial_solve_wit_6.
Axiom proof_of_line_intersection_impl_partial_solve_wit_7_pure : line_intersection_impl_partial_solve_wit_7_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_7 : line_intersection_impl_partial_solve_wit_7.
Axiom proof_of_line_intersection_impl_partial_solve_wit_8_pure : line_intersection_impl_partial_solve_wit_8_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_8 : line_intersection_impl_partial_solve_wit_8.
Axiom proof_of_line_intersection_impl_partial_solve_wit_9_pure : line_intersection_impl_partial_solve_wit_9_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_9 : line_intersection_impl_partial_solve_wit_9.
Axiom proof_of_line_intersection_impl_partial_solve_wit_10_pure : line_intersection_impl_partial_solve_wit_10_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_10 : line_intersection_impl_partial_solve_wit_10.
Axiom proof_of_line_intersection_impl_partial_solve_wit_11_pure : line_intersection_impl_partial_solve_wit_11_pure.
Axiom proof_of_line_intersection_impl_partial_solve_wit_11 : line_intersection_impl_partial_solve_wit_11.

End VC_Correct.
