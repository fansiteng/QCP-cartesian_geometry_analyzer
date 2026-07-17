/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.poly_arith_lib */
/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_ops_lib */

/*@ Extern Coq (poly_mul_Z : list Z -> list Z -> list Z)
               (poly_frac_add_num_Z : list Z -> list Z -> list Z -> list Z -> list Z)
               (poly_frac_add_den_Z : list Z -> list Z -> list Z)
               (poly_frac_add_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_sub_num_Z : list Z -> list Z -> list Z -> list Z -> list Z)
               (poly_frac_sub_den_Z : list Z -> list Z -> list Z)
               (poly_frac_sub_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_mul_num_Z : list Z -> list Z -> list Z)
               (poly_frac_mul_den_Z : list Z -> list Z -> list Z)
               (poly_frac_mul_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (poly_frac_div_num_Z : list Z -> list Z -> list Z)
               (poly_frac_div_den_Z : list Z -> list Z -> list Z)
               (poly_frac_div_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (rat_poly_store_Z : Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Assertion)
               (rat_poly_store_undef_Z : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Assertion)
               (poly_frac_add_call_ready_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (poly_frac_sub_call_ready_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (poly_frac_mul_call_ready_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
               (poly_frac_div_call_ready_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
*/

void poly_frac_add(struct rat_poly *out, int *tmp1, int *tmp2,
                   struct rat_poly *a, struct rat_poly *b)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den n m la_num la_den lb_num lb_den
    Require out != 0 && a != 0 && b != 0 &&
            poly_frac_add_call_ready_Z(la_num, la_den, lb_num, lb_den, n, m) &&
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               n + m - 1, m + m - 1) *
            rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, n, m, lb_num, lb_den) *
            IntArray::undef_full(tmp1, n + m - 1) *
            IntArray::undef_full(tmp2, n + m - 1)
    Ensure poly_frac_add_spec_R
             (la_num, la_den, lb_num, lb_den,
              poly_frac_add_num_Z(la_num, la_den, lb_num, lb_den),
              poly_frac_add_den_Z(la_den, lb_den)) &&
           rat_poly_store_Z
             (out, out_num, out_den, n + m - 1, m + m - 1,
              poly_frac_add_num_Z(la_num, la_den, lb_num, lb_den),
              poly_frac_add_den_Z(la_den, lb_den)) *
           rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, n, m, lb_num, lb_den) *
           IntArray::full(tmp1, n + m - 1, poly_mul_Z(la_num, lb_den)) *
           IntArray::full(tmp2, n + m - 1, poly_mul_Z(lb_num, la_den)) *
           emp
*/
;

void poly_frac_sub(struct rat_poly *out, int *tmp1, int *tmp2,
                   struct rat_poly *a, struct rat_poly *b)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den n m la_num la_den lb_num lb_den
    Require out != 0 && a != 0 && b != 0 &&
            poly_frac_sub_call_ready_Z(la_num, la_den, lb_num, lb_den, n, m) &&
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               n + m - 1, m + m - 1) *
            rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, n, m, lb_num, lb_den) *
            IntArray::undef_full(tmp1, n + m - 1) *
            IntArray::undef_full(tmp2, n + m - 1)
    Ensure poly_frac_sub_spec_R
             (la_num, la_den, lb_num, lb_den,
              poly_frac_sub_num_Z(la_num, la_den, lb_num, lb_den),
              poly_frac_sub_den_Z(la_den, lb_den)) &&
           rat_poly_store_Z
             (out, out_num, out_den, n + m - 1, m + m - 1,
              poly_frac_sub_num_Z(la_num, la_den, lb_num, lb_den),
              poly_frac_sub_den_Z(la_den, lb_den)) *
           rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, n, m, lb_num, lb_den) *
           IntArray::full(tmp1, n + m - 1, poly_mul_Z(la_num, lb_den)) *
           IntArray::full(tmp2, n + m - 1, poly_mul_Z(lb_num, la_den)) *
           emp
*/
;

void poly_frac_mul(struct rat_poly *out,
                   struct rat_poly *a, struct rat_poly *b)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den n m la_num la_den lb_num lb_den
    Require out != 0 && a != 0 && b != 0 &&
            poly_frac_mul_call_ready_Z(la_num, la_den, lb_num, lb_den, n, m) &&
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               n + n - 1, m + m - 1) *
            rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, n, m, lb_num, lb_den)
    Ensure poly_frac_mul_spec_R
             (la_num, la_den, lb_num, lb_den,
              poly_frac_mul_num_Z(la_num, lb_num),
              poly_frac_mul_den_Z(la_den, lb_den)) &&
           rat_poly_store_Z
             (out, out_num, out_den, n + n - 1, m + m - 1,
              poly_frac_mul_num_Z(la_num, lb_num),
              poly_frac_mul_den_Z(la_den, lb_den)) *
           rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, n, m, lb_num, lb_den)
*/
;

void poly_frac_div(struct rat_poly *out,
                   struct rat_poly *a, struct rat_poly *b)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den n m la_num la_den lb_num lb_den
    Require out != 0 && a != 0 && b != 0 &&
            poly_frac_div_call_ready_Z(la_num, la_den, lb_num, lb_den, n, m) &&
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               n + m - 1, m + n - 1) *
            rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, n, m, lb_num, lb_den)
    Ensure poly_frac_div_spec_R
             (la_num, la_den, lb_num, lb_den,
              poly_frac_div_num_Z(la_num, lb_den),
              poly_frac_div_den_Z(la_den, lb_num)) &&
           rat_poly_store_Z
             (out, out_num, out_den, n + m - 1, m + n - 1,
              poly_frac_div_num_Z(la_num, lb_den),
              poly_frac_div_den_Z(la_den, lb_num)) *
           rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, n, m, lb_num, lb_den)
*/
;
