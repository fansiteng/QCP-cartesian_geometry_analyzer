From SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer Require Import ellipse_goal ellipse_proof_auto ellipse_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include rat_geo_strategy_proof.
  Include ellipse_proof_auto.
  Include ellipse_proof_manual.
End VC_Correctness.
