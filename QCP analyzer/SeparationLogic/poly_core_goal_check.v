From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import poly_core_goal poly_core_proof_auto poly_core_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include poly_core_proof_auto.
  Include poly_core_proof_manual.
End VC_Correctness.
