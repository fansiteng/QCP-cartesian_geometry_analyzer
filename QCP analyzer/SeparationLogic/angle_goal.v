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
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.line_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.ellipse_frame_lib.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib.
Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.angle_frame_lib.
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

(*----- Function line_angle_impl -----*)

Definition line_angle_impl_entail_wit_1 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_angle_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out") out_det_num out_det_den out_dot_num out_dot_den old_out_det_num_deg old_out_det_den_deg old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> sub_tmp2)
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  EX (ws_sub_tmp2: Z)  (ws_sub_tmp1: Z) ,
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ” 
  &&  “ (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den ) ”
  &&  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_angle_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out") out_det_num out_det_den out_dot_num out_dot_den old_out_det_num_deg old_out_det_den_deg old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den ) ” 
  &&  “ (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m ) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (1 <= m) ” 
  &&  “ (1 <= n) ” 
  &&  “ (sub_tmp2 <> 0) ” 
  &&  “ (sub_tmp1 <> 0) ” 
  &&  “ (ws_pre_sub_tmp1 = sub_tmp1) ” 
  &&  “ (ws_pre_sub_tmp2 = sub_tmp2) ” 
  &&  “ (ws_pre_sub_tmp2 = sub_tmp2) ” 
  &&  “ (ws_pre_sub_tmp1 = sub_tmp1) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (dup_data_at_error &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
).

Definition line_angle_impl_entail_wit_1_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den ) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m ) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (((m + m ) - 1 ) < INT_MAX) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (((n + n ) - 1 ) < INT_MAX) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_5 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (1 <= m) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_6 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (1 <= n) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_7 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (sub_tmp2 <> 0) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_8 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (sub_tmp1 <> 0) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_9 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (ws_pre_sub_tmp1 = sub_tmp1) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_10 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (ws_pre_sub_tmp2 = sub_tmp2) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_11 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (ws_pre_sub_tmp2 = sub_tmp2) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_12 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (ws_pre_sub_tmp1 = sub_tmp1) ”
.

Definition line_angle_impl_entail_wit_1_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (sub_tmp2: Z) (sub_tmp1: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_pre_sub_tmp1: Z) (ws_pre_sub_tmp2: Z) (PreH1 : (ws_pre <> 0)) (PreH2 : (l1_pre <> 0)) (PreH3 : (l2_pre <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (ws_pre_sub_tmp1 <> 0)) (PreH9 : (ws_pre_sub_tmp2 <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (&((l1_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH13 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH14 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH15 : (&((l2_pre)  # "rat_line" ->ₛ "C") <> 0)) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH21 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH22 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH23 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH24 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_pre_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_pre_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (dup_data_at_error &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1") )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
.

Definition line_angle_impl_entail_wit_2 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) (PreH22 : (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  EX (ws_sub_tmp2: Z)  (ws_sub_tmp1: Z) ,
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m ) ” 
  &&  “ (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) (PreH22 : (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den ) ” 
  &&  “ (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
).

Definition line_angle_impl_entail_wit_2_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) (PreH22 : (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den ) ”
.

Definition line_angle_impl_entail_wit_2_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) (PreH22 : (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m ) ”
.

Definition line_angle_impl_entail_wit_2_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den lb2_num lb2_den (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) (PreH22 : (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
.

Definition line_angle_impl_entail_wit_3 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH17 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  EX (ws_sub_tmp2: Z)  (ws_sub_tmp1: Z) ,
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= ((2 * n ) - 1 )) ” 
  &&  “ (1 <= ((2 * m ) - 1 )) ” 
  &&  “ (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH17 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ) ” 
  &&  “ (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
).

Definition line_angle_impl_entail_wit_3_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH17 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ) ”
.

Definition line_angle_impl_entail_wit_3_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH17 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_angle_impl_entail_wit_3_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH17 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ”
.

Definition line_angle_impl_entail_wit_3_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH17 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ”
.

Definition line_angle_impl_entail_wit_3_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la2_num la2_den lb1_num lb1_den (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= n)) (PreH13 : (1 <= m)) (PreH14 : (((n + n ) - 1 ) < INT_MAX)) (PreH15 : (((m + m ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH17 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
.

Definition line_angle_impl_entail_wit_4 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= ((2 * n ) - 1 ))) (PreH13 : (1 <= ((2 * m ) - 1 ))) (PreH14 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH15 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH17 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
|--
  EX (ws_sub_tmp2: Z)  (ws_sub_tmp1: Z) ,
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m ) ” 
  &&  “ (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= ((2 * n ) - 1 ))) (PreH13 : (1 <= ((2 * m ) - 1 ))) (PreH14 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH15 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH17 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
|--
  “ (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den ) ” 
  &&  “ (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
).

Definition line_angle_impl_entail_wit_4_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= ((2 * n ) - 1 ))) (PreH13 : (1 <= ((2 * m ) - 1 ))) (PreH14 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH15 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH17 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
|--
  “ (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den ) ”
.

Definition line_angle_impl_entail_wit_4_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= ((2 * n ) - 1 ))) (PreH13 : (1 <= ((2 * m ) - 1 ))) (PreH14 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH15 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH17 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
|--
  “ (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m ) ”
.

Definition line_angle_impl_entail_wit_4_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_sub_spec_R (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH3 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH4 : (ws_sub_tmp1_2 <> 0)) (PreH5 : (ws_sub_tmp2_2 <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH11 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH12 : (1 <= ((2 * n ) - 1 ))) (PreH13 : (1 <= ((2 * m ) - 1 ))) (PreH14 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH15 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH16 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH17 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH18 : (line_angle_dims_ok_Z n m )) (PreH19 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH22 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_sub_num_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) (poly_frac_sub_den_Z ((poly_frac_mul_den_Z (la1_den) (lb2_den))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (lb2_num))) ((poly_frac_mul_den_Z (la2_den) (lb1_den)))) )
  **  (IntArray.full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la2_num) (lb1_num))) ((poly_frac_mul_den_Z (la1_den) (lb2_den)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
.

Definition line_angle_impl_entail_wit_5 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den la2_num la2_den (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m )) (PreH16 : (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  EX (ws_sub_tmp2: Z)  (ws_sub_tmp1: Z) ,
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m ) ” 
  &&  “ (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den la2_num la2_den (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m )) (PreH16 : (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den ) ” 
  &&  “ (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m ) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
).

Definition line_angle_impl_entail_wit_5_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den la2_num la2_den (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m )) (PreH16 : (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den ) ”
.

Definition line_angle_impl_entail_wit_5_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den la2_num la2_den (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m )) (PreH16 : (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m ) ”
.

Definition line_angle_impl_entail_wit_5_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R la1_num la1_den la2_num la2_den (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m )) (PreH16 : (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
.

Definition line_angle_impl_entail_wit_6 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lb2_num lb2_den (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (1 <= n)) (PreH10 : (1 <= m)) (PreH11 : (((n + n ) - 1 ) < INT_MAX)) (PreH12 : (((m + m ) - 1 ) < INT_MAX)) (PreH13 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH14 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH15 : (line_angle_dims_ok_Z n m )) (PreH16 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1_2)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2_2)
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  EX (ws_sub_tmp2: Z)  (ws_sub_tmp1: Z) ,
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (1 <= ((2 * n ) - 1 )) ” 
  &&  “ (1 <= ((2 * m ) - 1 )) ” 
  &&  “ (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lb2_num lb2_den (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (1 <= n)) (PreH10 : (1 <= m)) (PreH11 : (((n + n ) - 1 ) < INT_MAX)) (PreH12 : (((m + m ) - 1 ) < INT_MAX)) (PreH13 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH14 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH15 : (line_angle_dims_ok_Z n m )) (PreH16 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ) ” 
  &&  “ (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ”
  &&  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
).

Definition line_angle_impl_entail_wit_6_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lb2_num lb2_den (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (1 <= n)) (PreH10 : (1 <= m)) (PreH11 : (((n + n ) - 1 ) < INT_MAX)) (PreH12 : (((m + m ) - 1 ) < INT_MAX)) (PreH13 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH14 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH15 : (line_angle_dims_ok_Z n m )) (PreH16 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ) ”
.

Definition line_angle_impl_entail_wit_6_split_goal_2 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lb2_num lb2_den (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (1 <= n)) (PreH10 : (1 <= m)) (PreH11 : (((n + n ) - 1 ) < INT_MAX)) (PreH12 : (((m + m ) - 1 ) < INT_MAX)) (PreH13 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH14 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH15 : (line_angle_dims_ok_Z n m )) (PreH16 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_angle_impl_entail_wit_6_split_goal_3 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lb2_num lb2_den (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (1 <= n)) (PreH10 : (1 <= m)) (PreH11 : (((n + n ) - 1 ) < INT_MAX)) (PreH12 : (((m + m ) - 1 ) < INT_MAX)) (PreH13 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH14 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH15 : (line_angle_dims_ok_Z n m )) (PreH16 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ”
.

Definition line_angle_impl_entail_wit_6_split_goal_4 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lb2_num lb2_den (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (1 <= n)) (PreH10 : (1 <= m)) (PreH11 : (((n + n ) - 1 ) < INT_MAX)) (PreH12 : (((m + m ) - 1 ) < INT_MAX)) (PreH13 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH14 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH15 : (line_angle_dims_ok_Z n m )) (PreH16 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ”
.

Definition line_angle_impl_entail_wit_6_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1_2: Z) (ws_sub_tmp2_2: Z) (PreH1 : (poly_frac_mul_spec_R lb1_num lb1_den lb2_num lb2_den (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1_2 <> 0)) (PreH4 : (ws_sub_tmp2_2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (1 <= n)) (PreH10 : (1 <= m)) (PreH11 : (((n + n ) - 1 ) < INT_MAX)) (PreH12 : (((m + m ) - 1 ) < INT_MAX)) (PreH13 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH14 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH15 : (line_angle_dims_ok_Z n m )) (PreH16 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (IntArray.undef_full ws_sub_tmp1_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2_2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
.

Definition line_angle_impl_entail_wit_7 := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (poly_frac_add_spec_R (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) (poly_frac_add_num_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) (poly_frac_add_den_Z ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (1 <= ((2 * n ) - 1 ))) (PreH8 : (1 <= ((2 * m ) - 1 ))) (PreH9 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH10 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH11 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH12 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH13 : (line_angle_dims_ok_Z n m )) (PreH14 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH15 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH16 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_add_num_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) (poly_frac_add_den_Z ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (IntArray.full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )
  **  (IntArray.full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
|--
  EX (v_2: Z)  (v: Z) ,
  “ (line_angle_result_ok_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) ) ”
  &&  (rat_angle_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out") out_det_num out_det_den out_dot_num out_dot_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> v)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full v_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (poly_frac_add_spec_R (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) (poly_frac_add_num_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) (poly_frac_add_den_Z ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (1 <= ((2 * n ) - 1 ))) (PreH8 : (1 <= ((2 * m ) - 1 ))) (PreH9 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH10 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH11 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH12 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH13 : (line_angle_dims_ok_Z n m )) (PreH14 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH15 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH16 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_add_num_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) (poly_frac_add_den_Z ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )
  **  (IntArray.full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )
  **  (IntArray.full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
|--
  “ (line_angle_result_ok_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) ) ”
  &&  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
).

Definition line_angle_impl_entail_wit_7_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (poly_frac_add_spec_R (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) (poly_frac_add_num_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) (poly_frac_add_den_Z ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (1 <= ((2 * n ) - 1 ))) (PreH8 : (1 <= ((2 * m ) - 1 ))) (PreH9 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH10 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH11 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH12 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH13 : (line_angle_dims_ok_Z n m )) (PreH14 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH15 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH16 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_add_num_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) (poly_frac_add_den_Z ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )
  **  (IntArray.full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )
  **  (IntArray.full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
|--
  “ (line_angle_result_ok_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) ) ”
.

Definition line_angle_impl_entail_wit_7_split_goal_spatial := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (poly_frac_add_spec_R (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) (poly_frac_add_num_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) (poly_frac_add_den_Z ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (1 <= ((2 * n ) - 1 ))) (PreH8 : (1 <= ((2 * m ) - 1 ))) (PreH9 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH10 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH11 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH12 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH13 : (line_angle_dims_ok_Z n m )) (PreH14 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH15 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH16 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_frac_add_num_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) (poly_frac_add_den_Z ((poly_frac_mul_den_Z (la1_den) (la2_den))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )
  **  (IntArray.full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (la1_num) (la2_num))) ((poly_frac_mul_den_Z (lb1_den) (lb2_den)))) )
  **  (IntArray.full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) (poly_mul_Z ((poly_frac_mul_num_Z (lb1_num) (lb2_num))) ((poly_frac_mul_den_Z (la1_den) (la2_den)))) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
|--
  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
.

Definition line_angle_impl_return_wit_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (v_3: Z) (v_4: Z) (PreH1 : (line_angle_result_ok_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )) ,
  (rat_angle_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out") out_det_num out_det_den out_dot_num out_dot_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> v_3)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> v_4)
  **  (IntArray.undef_full v_3 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full v_4 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  EX (v_2: Z)  (v: Z) ,
  “ (line_angle_result_ok_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) ) ”
  &&  (rat_angle_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out") out_det_num out_det_den out_dot_num out_dot_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_dot_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> v)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> v_2)
  **  (IntArray.undef_full v (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full v_2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
.

Definition line_angle_impl_partial_solve_wit_1_pure := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m )) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) (PreH21 : (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_angle_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out") out_det_num out_det_den out_dot_num out_dot_den old_out_det_num_deg old_out_det_den_deg old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ”
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m )) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) (PreH21 : (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ”
).

Definition line_angle_impl_partial_solve_wit_1_pure_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m )) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) (PreH21 : (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den )) ,
  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ”
.

Definition line_angle_impl_partial_solve_wit_1_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (old_tmp_mul1_den_deg: Z) (old_tmp_mul1_num_deg: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m )) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) (PreH21 : (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den )) ,
  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_angle_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out") out_det_num out_det_den out_dot_num out_dot_den old_out_det_num_deg old_out_det_den_deg old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la1_num la1_den lb2_num lb2_den n m ) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z la1_num la1_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ” 
  &&  “ (poly_frac_mul_int_safe_Z la1_num la1_den lb2_num lb2_den ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den old_tmp_mul1_num_deg old_tmp_mul1_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((2 * n ) - 1 ) ((2 * m ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
.

Definition line_angle_impl_partial_solve_wit_1 := line_angle_impl_partial_solve_wit_1_pure -> line_angle_impl_partial_solve_wit_1_aux.

Definition line_angle_impl_partial_solve_wit_2_pure := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH16 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ”
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH16 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ”
).

Definition line_angle_impl_partial_solve_wit_2_pure_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH16 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
|--
  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ”
.

Definition line_angle_impl_partial_solve_wit_2_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (old_tmp_mul2_den_deg: Z) (old_tmp_mul2_num_deg: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= n)) (PreH12 : (1 <= m)) (PreH13 : (((n + n ) - 1 ) < INT_MAX)) (PreH14 : (((m + m ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m )) (PreH16 : (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la2_num la2_den lb1_num lb1_den n m ) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z la2_num la2_den lb1_num lb1_den n m ) ” 
  &&  “ (poly_frac_mul_int_safe_Z la2_num la2_den lb1_num lb1_den ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den old_tmp_mul2_num_deg old_tmp_mul2_den_deg ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
.

Definition line_angle_impl_partial_solve_wit_2 := line_angle_impl_partial_solve_wit_2_pure -> line_angle_impl_partial_solve_wit_2_aux.

Definition line_angle_impl_partial_solve_wit_3_pure := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= ((2 * n ) - 1 ))) (PreH12 : (1 <= ((2 * m ) - 1 ))) (PreH13 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH14 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH16 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= ((2 * n ) - 1 ))) (PreH12 : (1 <= ((2 * m ) - 1 ))) (PreH13 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH14 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH16 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
|--
  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
).

Definition line_angle_impl_partial_solve_wit_3_pure_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= ((2 * n ) - 1 ))) (PreH12 : (1 <= ((2 * m ) - 1 ))) (PreH13 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH14 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH16 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
|--
  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_angle_impl_partial_solve_wit_3_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (old_out_det_den_deg: Z) (old_out_det_num_deg: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0)) (PreH2 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH3 : (ws_sub_tmp1 <> 0)) (PreH4 : (ws_sub_tmp2 <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH8 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH10 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH11 : (1 <= ((2 * n ) - 1 ))) (PreH12 : (1 <= ((2 * m ) - 1 ))) (PreH13 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH14 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH15 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH16 : (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )) (PreH17 : (line_angle_dims_ok_Z n m )) (PreH18 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH20 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH21 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (poly_frac_sub_call_ready_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= ((2 * n ) - 1 )) ” 
  &&  “ (1 <= ((2 * m ) - 1 )) ” 
  &&  “ (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (poly_frac_sub_int_safe_Z (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_det_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den old_out_det_num_deg old_out_det_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (lb2_num)) (poly_frac_mul_den_Z (la1_den) (lb2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la2_num) (lb1_num)) (poly_frac_mul_den_Z (la2_den) (lb1_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
.

Definition line_angle_impl_partial_solve_wit_3 := line_angle_impl_partial_solve_wit_3_pure -> line_angle_impl_partial_solve_wit_3_aux.

Definition line_angle_impl_partial_solve_wit_4_pure := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (1 <= n)) (PreH11 : (1 <= m)) (PreH12 : (((n + n ) - 1 ) < INT_MAX)) (PreH13 : (((m + m ) - 1 ) < INT_MAX)) (PreH14 : (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m )) (PreH15 : (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den )) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la1_num la1_den la2_num la2_den n m ) ”
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (1 <= n)) (PreH11 : (1 <= m)) (PreH12 : (((n + n ) - 1 ) < INT_MAX)) (PreH13 : (((m + m ) - 1 ) < INT_MAX)) (PreH14 : (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m )) (PreH15 : (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den )) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_call_ready_Z la1_num la1_den la2_num la2_den n m ) ”
).

Definition line_angle_impl_partial_solve_wit_4_pure_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (1 <= n)) (PreH11 : (1 <= m)) (PreH12 : (((n + n ) - 1 ) < INT_MAX)) (PreH13 : (((m + m ) - 1 ) < INT_MAX)) (PreH14 : (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m )) (PreH15 : (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den )) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_call_ready_Z la1_num la1_den la2_num la2_den n m ) ”
.

Definition line_angle_impl_partial_solve_wit_4_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH6 : (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH7 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0)) (PreH9 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH10 : (1 <= n)) (PreH11 : (1 <= m)) (PreH12 : (((n + n ) - 1 ) < INT_MAX)) (PreH13 : (((m + m ) - 1 ) < INT_MAX)) (PreH14 : (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m )) (PreH15 : (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den )) (PreH16 : (line_angle_dims_ok_Z n m )) (PreH17 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH18 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH19 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z la1_num la1_den la2_num la2_den n m ) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "A") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z la1_num la1_den la2_num la2_den n m ) ” 
  &&  “ (poly_frac_mul_int_safe_Z la1_num la1_den la2_num la2_den ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
.

Definition line_angle_impl_partial_solve_wit_4 := line_angle_impl_partial_solve_wit_4_pure -> line_angle_impl_partial_solve_wit_4_aux.

Definition line_angle_impl_partial_solve_wit_5_pure := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH7 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + n ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH13 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH14 : (line_angle_dims_ok_Z n m )) (PreH15 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH16 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lb2_num lb2_den n m ) ”
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH7 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + n ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH13 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH14 : (line_angle_dims_ok_Z n m )) (PreH15 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH16 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lb2_num lb2_den n m ) ”
).

Definition line_angle_impl_partial_solve_wit_5_pure_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH7 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + n ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH13 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH14 : (line_angle_dims_ok_Z n m )) (PreH15 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH16 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
|--
  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lb2_num lb2_den n m ) ”
.

Definition line_angle_impl_partial_solve_wit_5_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH7 : (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0)) (PreH8 : (1 <= n)) (PreH9 : (1 <= m)) (PreH10 : (((n + n ) - 1 ) < INT_MAX)) (PreH11 : (((m + m ) - 1 ) < INT_MAX)) (PreH12 : (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m )) (PreH13 : (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den )) (PreH14 : (line_angle_dims_ok_Z n m )) (PreH15 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH16 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH17 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (poly_frac_mul_call_ready_Z lb1_num lb1_den lb2_num lb2_den n m ) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (&((l1_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (&((l2_pre)  # "rat_line" ->ₛ "B") <> 0) ” 
  &&  “ (1 <= n) ” 
  &&  “ (1 <= m) ” 
  &&  “ (((n + n ) - 1 ) < INT_MAX) ” 
  &&  “ (((m + m ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z lb1_num lb1_den lb2_num lb2_den n m ) ” 
  &&  “ (poly_frac_mul_int_safe_Z lb1_num lb1_den lb2_num lb2_den ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((n + n ) - 1 ) ((m + m ) - 1 ) ((n + n ) - 1 ) ((m + m ) - 1 ) )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((n + n ) - 1 ) ((m + m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp1 (((2 * n ) + (2 * m ) ) - 3 ) )
  **  (IntArray.undef_full ws_sub_tmp2 (((2 * n ) + (2 * m ) ) - 3 ) )
.

Definition line_angle_impl_partial_solve_wit_5 := line_angle_impl_partial_solve_wit_5_pure -> line_angle_impl_partial_solve_wit_5_aux.

Definition line_angle_impl_partial_solve_wit_6_pure := 
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (1 <= ((2 * n ) - 1 ))) (PreH7 : (1 <= ((2 * m ) - 1 ))) (PreH8 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH9 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH10 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH11 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH12 : (line_angle_dims_ok_Z n m )) (PreH13 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH14 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH15 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (poly_frac_add_call_ready_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
) \/
(
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (1 <= ((2 * n ) - 1 ))) (PreH7 : (1 <= ((2 * m ) - 1 ))) (PreH8 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH9 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH10 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH11 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH12 : (line_angle_dims_ok_Z n m )) (PreH13 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH14 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH15 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
|--
  “ (poly_frac_add_call_ready_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
).

Definition line_angle_impl_partial_solve_wit_6_pure_split_goal_1 := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (1 <= ((2 * n ) - 1 ))) (PreH7 : (1 <= ((2 * m ) - 1 ))) (PreH8 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH9 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH10 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH11 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH12 : (line_angle_dims_ok_Z n m )) (PreH13 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH14 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH15 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((( &( "ws" ) )) # Ptr  |-> ws_pre)
  **  ((( &( "l1" ) )) # Ptr  |-> l1_pre)
  **  ((( &( "l2" ) )) # Ptr  |-> l2_pre)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
|--
  “ (poly_frac_add_call_ready_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ”
.

Definition line_angle_impl_partial_solve_wit_6_aux := 
forall (l2_pre: Z) (l1_pre: Z) (ws_pre: Z) (lc2_den: (@list Z)) (lc2_num: (@list Z)) (lb2_den: (@list Z)) (lb2_num: (@list Z)) (la2_den: (@list Z)) (la2_num: (@list Z)) (lc1_den: (@list Z)) (lc1_num: (@list Z)) (lb1_den: (@list Z)) (lb1_num: (@list Z)) (la1_den: (@list Z)) (la1_num: (@list Z)) (m: Z) (n: Z) (c2_den: Z) (c2_num: Z) (b2_den: Z) (b2_num: Z) (a2_den: Z) (a2_num: Z) (c1_den: Z) (c1_num: Z) (b1_den: Z) (b1_num: Z) (a1_den: Z) (a1_num: Z) (tmp_mul2_den: Z) (tmp_mul2_num: Z) (tmp_mul1_den: Z) (tmp_mul1_num: Z) (old_out_dot_den_deg: Z) (old_out_dot_num_deg: Z) (out_dot_den: Z) (out_dot_num: Z) (out_det_den: Z) (out_det_num: Z) (ws_sub_tmp1: Z) (ws_sub_tmp2: Z) (PreH1 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0)) (PreH2 : (ws_sub_tmp1 <> 0)) (PreH3 : (ws_sub_tmp2 <> 0)) (PreH4 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0)) (PreH5 : (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0)) (PreH6 : (1 <= ((2 * n ) - 1 ))) (PreH7 : (1 <= ((2 * m ) - 1 ))) (PreH8 : (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH9 : (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX)) (PreH10 : (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) )) (PreH11 : (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )) (PreH12 : (line_angle_dims_ok_Z n m )) (PreH13 : (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH14 : (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m )) (PreH15 : (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den )) ,
  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
  **  (rat_line_store_Z l1_pre a1_num a1_den b1_num b1_den c1_num c1_den n m la1_num la1_den lb1_num lb1_den lc1_num lc1_den )
  **  (rat_line_store_Z l2_pre a2_num a2_den b2_num b2_den c2_num c2_den n m la2_num la2_den lb2_num lb2_den lc2_num lc2_den )
|--
  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (poly_frac_add_call_ready_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") <> 0) ” 
  &&  “ (ws_sub_tmp1 <> 0) ” 
  &&  “ (ws_sub_tmp2 <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") <> 0) ” 
  &&  “ (&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") <> 0) ” 
  &&  “ (1 <= ((2 * n ) - 1 )) ” 
  &&  “ (1 <= ((2 * m ) - 1 )) ” 
  &&  “ (((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) < INT_MAX) ” 
  &&  “ (rat_poly_pair_wf_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ((2 * n ) - 1 ) ((2 * m ) - 1 ) ) ” 
  &&  “ (poly_frac_add_int_safe_Z (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) ) ” 
  &&  “ (line_angle_dims_ok_Z n m ) ” 
  &&  “ (line_angle_input_wf_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_dot_call_ready_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den n m ) ” 
  &&  “ (line_angle_all_int_safe_Z la1_num la1_den lb1_num lb1_den la2_num la2_den lb2_num lb2_den ) ”
  &&  (rat_poly_store_undef_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "dot") out_dot_num out_dot_den old_out_dot_num_deg old_out_dot_den_deg ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) ((((2 * m ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul1") tmp_mul1_num tmp_mul1_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (la1_num) (la2_num)) (poly_frac_mul_den_Z (la1_den) (la2_den)) )
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "tmp_mul2") tmp_mul2_num tmp_mul2_den ((2 * n ) - 1 ) ((2 * m ) - 1 ) (poly_frac_mul_num_Z (lb1_num) (lb2_num)) (poly_frac_mul_den_Z (lb1_den) (lb2_den)) )
  **  (IntArray.undef_full ws_sub_tmp1 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (IntArray.undef_full ws_sub_tmp2 ((((2 * n ) - 1 ) + ((2 * m ) - 1 ) ) - 1 ) )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "C") c2_num c2_den n m lc2_num lc2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "B") b2_num b2_den n m lb2_num lb2_den )
  **  (rat_poly_store_Z &((l2_pre)  # "rat_line" ->ₛ "A") a2_num a2_den n m la2_num la2_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "C") c1_num c1_den n m lc1_num lc1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "B") b1_num b1_den n m lb1_num lb1_den )
  **  (rat_poly_store_Z &((l1_pre)  # "rat_line" ->ₛ "A") a1_num a1_den n m la1_num la1_den )
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp1")) # Ptr  |-> ws_sub_tmp1)
  **  ((&((ws_pre)  # "rat_line_angle_workspace" ->ₛ "sub_tmp2")) # Ptr  |-> ws_sub_tmp2)
  **  (rat_poly_store_Z &((ws_pre)  # "rat_line_angle_workspace" ->ₛ "out" .ₛ "det") out_det_num out_det_den (((2 * n ) + (2 * m ) ) - 3 ) ((4 * m ) - 3 ) (line_det_num_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) (line_det_den_Z (la1_num) (la1_den) (lb1_num) (lb1_den) (la2_num) (la2_den) (lb2_num) (lb2_den)) )
.

Definition line_angle_impl_partial_solve_wit_6 := line_angle_impl_partial_solve_wit_6_pure -> line_angle_impl_partial_solve_wit_6_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include rat_geo_Strategy_Correct.

Axiom proof_of_line_angle_impl_entail_wit_1 : line_angle_impl_entail_wit_1.
Axiom proof_of_line_angle_impl_entail_wit_2 : line_angle_impl_entail_wit_2.
Axiom proof_of_line_angle_impl_entail_wit_3 : line_angle_impl_entail_wit_3.
Axiom proof_of_line_angle_impl_entail_wit_4 : line_angle_impl_entail_wit_4.
Axiom proof_of_line_angle_impl_entail_wit_5 : line_angle_impl_entail_wit_5.
Axiom proof_of_line_angle_impl_entail_wit_6 : line_angle_impl_entail_wit_6.
Axiom proof_of_line_angle_impl_entail_wit_7 : line_angle_impl_entail_wit_7.
Axiom proof_of_line_angle_impl_return_wit_1 : line_angle_impl_return_wit_1.
Axiom proof_of_line_angle_impl_partial_solve_wit_1_pure : line_angle_impl_partial_solve_wit_1_pure.
Axiom proof_of_line_angle_impl_partial_solve_wit_1 : line_angle_impl_partial_solve_wit_1.
Axiom proof_of_line_angle_impl_partial_solve_wit_2_pure : line_angle_impl_partial_solve_wit_2_pure.
Axiom proof_of_line_angle_impl_partial_solve_wit_2 : line_angle_impl_partial_solve_wit_2.
Axiom proof_of_line_angle_impl_partial_solve_wit_3_pure : line_angle_impl_partial_solve_wit_3_pure.
Axiom proof_of_line_angle_impl_partial_solve_wit_3 : line_angle_impl_partial_solve_wit_3.
Axiom proof_of_line_angle_impl_partial_solve_wit_4_pure : line_angle_impl_partial_solve_wit_4_pure.
Axiom proof_of_line_angle_impl_partial_solve_wit_4 : line_angle_impl_partial_solve_wit_4.
Axiom proof_of_line_angle_impl_partial_solve_wit_5_pure : line_angle_impl_partial_solve_wit_5_pure.
Axiom proof_of_line_angle_impl_partial_solve_wit_5 : line_angle_impl_partial_solve_wit_5.
Axiom proof_of_line_angle_impl_partial_solve_wit_6_pure : line_angle_impl_partial_solve_wit_6_pure.
Axiom proof_of_line_angle_impl_partial_solve_wit_6 : line_angle_impl_partial_solve_wit_6.

End VC_Correct.
