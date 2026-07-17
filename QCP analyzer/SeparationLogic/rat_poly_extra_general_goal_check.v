From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_poly_extra_general_goal rat_poly_extra_general_proof_auto rat_poly_extra_general_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include rat_poly_extra_general_proof_auto.
  Include rat_poly_extra_general_proof_manual.
End VC_Correctness.
