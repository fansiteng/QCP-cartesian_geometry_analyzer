From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import rat_conic_secant_goal rat_conic_secant_proof_auto rat_conic_secant_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include rat_conic_secant_strategy_proof.
  Include rat_conic_secant_proof_auto.
  Include rat_conic_secant_proof_manual.
End VC_Correctness.
