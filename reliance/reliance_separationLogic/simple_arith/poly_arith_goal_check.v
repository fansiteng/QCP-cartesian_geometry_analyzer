From SimpleC.EE.QCP_demos_LLM Require Import poly_arith_goal poly_arith_proof_auto poly_arith_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include poly_arith_proof_auto.
  Include poly_arith_proof_manual.
End VC_Correctness.
