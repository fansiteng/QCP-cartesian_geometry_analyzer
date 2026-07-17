Require Import Coq.ZArith.ZArith.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import IntLib.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Import poly_arith_geometry.

Local Open Scope Z_scope.

Definition poly_frac_add_call_ready_Z
  (la_num la_den lb_num lb_den : list Z) (n m : Z) : Prop :=
  1 <= n /\
  1 <= m /\
  n + m - 1 < INT_MAX /\
  m + m - 1 < INT_MAX /\
  rat_poly_pair_wf_Z la_num la_den lb_num lb_den n m /\
  poly_frac_add_int_safe_Z la_num la_den lb_num lb_den.

Definition poly_frac_mul_call_ready_Z
  (la_num la_den lb_num lb_den : list Z) (n m : Z) : Prop :=
  1 <= n /\
  1 <= m /\
  n + n - 1 < INT_MAX /\
  m + m - 1 < INT_MAX /\
  rat_poly_pair_wf_Z la_num la_den lb_num lb_den n m /\
  poly_frac_mul_int_safe_Z la_num la_den lb_num lb_den.

Definition poly_frac_sub_call_ready_Z
  (la_num la_den lb_num lb_den : list Z) (n m : Z) : Prop :=
  1 <= n /\
  1 <= m /\
  n + m - 1 < INT_MAX /\
  m + m - 1 < INT_MAX /\
  rat_poly_pair_wf_Z la_num la_den lb_num lb_den n m /\
  poly_frac_sub_int_safe_Z la_num la_den lb_num lb_den.

Definition poly_frac_div_call_ready_Z
  (la_num la_den lb_num lb_den : list Z) (n m : Z) : Prop :=
  1 <= n /\
  1 <= m /\
  n + m - 1 < INT_MAX /\
  m + n - 1 < INT_MAX /\
  rat_poly_pair_wf_Z la_num la_den lb_num lb_den n m /\
  poly_nonzero_Z lb_num /\
  poly_frac_div_int_safe_Z la_num la_den lb_num lb_den.
