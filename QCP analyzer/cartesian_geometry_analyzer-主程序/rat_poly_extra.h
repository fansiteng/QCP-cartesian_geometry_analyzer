/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.rat_poly_extra_lib */

/*@ Extern Coq (poly_mul_Z : list Z -> list Z -> list Z)
               (rat_poly_max_Z : Z -> Z -> Z)
               (poly_neg_Z : list Z -> list Z)
               (poly_pad_Z : list Z -> Z -> list Z)
               (poly_frac_add_num_Z : list Z -> list Z -> list Z -> list Z -> list Z)
               (poly_frac_add_den_Z : list Z -> list Z -> list Z)
               (poly_frac_sub_num_Z : list Z -> list Z -> list Z -> list Z -> list Z)
               (poly_frac_sub_den_Z : list Z -> list Z -> list Z)
               (poly_frac_mul_num_Z : list Z -> list Z -> list Z)
               (poly_frac_mul_den_Z : list Z -> list Z -> list Z)
               (poly_frac_div_num_Z : list Z -> list Z -> list Z)
               (poly_frac_div_den_Z : list Z -> list Z -> list Z)
               (rat_poly_neg_call_ready_Z : list Z -> list Z -> Z -> Z -> Prop)
               (rat_poly_neg_spec_R : list Z -> list Z -> list Z -> list Z -> Prop)
               (rat_poly_pad_call_ready_Z : list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_pad_spec_R : list Z -> list Z -> Z -> Z -> list Z -> list Z -> Prop)
               (rat_poly_pad_pair_call_ready_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_pad_pair_spec_R : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z -> list Z -> Prop)
               (rat_poly_add_general_call_ready_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_sub_general_call_ready_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_mul_general_call_ready_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_div_general_call_ready_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_add_general_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_sub_general_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_mul_general_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_div_general_spec_R : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_general_num_deg_Z : Z -> Z -> Z)
               (rat_poly_general_den_deg_Z : Z -> Z -> Z)
               (rat_poly_general_pad_num_Z : list Z -> Z -> Z -> list Z)
               (rat_poly_general_pad_den_Z : list Z -> Z -> Z -> list Z)
               (rat_poly_add_general_num_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (rat_poly_add_general_den_Z : list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_sub_general_num_Z : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (rat_poly_sub_general_den_Z : list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_mul_general_num_Z : list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_mul_general_den_Z : list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_div_general_num_Z : list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (rat_poly_div_general_den_Z : list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (rat_poly_store_Z : Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Assertion)
               (rat_poly_store_undef_Z : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Assertion)
*/

struct rat_poly;
struct rat_poly_binary_workspace;

void rat_poly_neg(struct rat_poly *out, struct rat_poly *a)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den n m la_num la_den
    Require out != 0 && a != 0 &&
            rat_poly_neg_call_ready_Z(la_num, la_den, n, m) &&
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg, n, m) *
            rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den)
    Ensure rat_poly_neg_spec_R(la_num, la_den, poly_neg_Z(la_num), la_den) &&
           rat_poly_store_Z(out, out_num, out_den, n, m,
                            poly_neg_Z(la_num), la_den) *
           rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den)
*/
;

void rat_poly_pad(struct rat_poly *out, struct rat_poly *a,
                  int target_num_deg, int target_den_deg)
/*@ With out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den n m la_num la_den
    Require out != 0 && a != 0 &&
            rat_poly_pad_call_ready_Z
              (la_num, la_den, n, m, target_num_deg, target_den_deg) &&
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               target_num_deg, target_den_deg) *
            rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den, target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) &&
           rat_poly_store_Z
             (out, out_num, out_den, target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) *
           rat_poly_store_Z(a, a_num, a_den, n, m, la_num, la_den)
*/
;

void rat_poly_pad_pair(struct rat_poly_binary_workspace *ws,
                       struct rat_poly *a,
                       struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         a_num a_den b_num b_den an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_pad_pair_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
    Ensure rat_poly_pad_pair_spec_R
             (la_num, la_den, lb_num, lb_den, an, am, bn, bm,
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) &&
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
*/
;

void rat_poly_add_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den sub_tmp1 sub_tmp2
         an am bn bm la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_add_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1,
               rat_poly_general_den_deg_Z(am, bm) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
            store(&(ws->sub_tmp1), int*, sub_tmp1) *
            store(&(ws->sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full
              (sub_tmp1,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            IntArray::undef_full
              (sub_tmp2,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1)
    Ensure rat_poly_add_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_add_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_add_general_den_Z(la_den, lb_den, am, bm),
              an, am, bn, bm) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_general_den_deg_Z(am, bm) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_add_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_add_general_den_Z(la_den, lb_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
           store(&(ws->sub_tmp1), int*, sub_tmp1) *
           store(&(ws->sub_tmp2), int*, sub_tmp2) *
           IntArray::full
             (sub_tmp1,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              poly_mul_Z
                (rat_poly_general_pad_num_Z(la_num, an, bn),
                 rat_poly_general_pad_den_Z(lb_den, am, bm))) *
           IntArray::full
             (sub_tmp2,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              poly_mul_Z
                (rat_poly_general_pad_num_Z(lb_num, an, bn),
                 rat_poly_general_pad_den_Z(la_den, am, bm)))
*/
;

void rat_poly_sub_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den sub_tmp1 sub_tmp2
         an am bn bm la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_sub_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1,
               rat_poly_general_den_deg_Z(am, bm) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
            store(&(ws->sub_tmp1), int*, sub_tmp1) *
            store(&(ws->sub_tmp2), int*, sub_tmp2) *
            IntArray::undef_full
              (sub_tmp1,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            IntArray::undef_full
              (sub_tmp2,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1)
    Ensure rat_poly_sub_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_sub_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_sub_general_den_Z(la_den, lb_den, am, bm),
              an, am, bn, bm) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_general_den_deg_Z(am, bm) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_sub_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_sub_general_den_Z(la_den, lb_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den) *
           store(&(ws->sub_tmp1), int*, sub_tmp1) *
           store(&(ws->sub_tmp2), int*, sub_tmp2) *
           IntArray::full
             (sub_tmp1,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              poly_mul_Z
                (rat_poly_general_pad_num_Z(la_num, an, bn),
                 rat_poly_general_pad_den_Z(lb_den, am, bm))) *
           IntArray::full
             (sub_tmp2,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              poly_mul_Z
                (rat_poly_general_pad_num_Z(lb_num, an, bn),
                 rat_poly_general_pad_den_Z(la_den, am, bm)))
*/
;

void rat_poly_mul_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_mul_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_num_deg_Z(an, bn) - 1,
               rat_poly_general_den_deg_Z(am, bm) +
                 rat_poly_general_den_deg_Z(am, bm) - 1) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
    Ensure rat_poly_mul_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_mul_general_num_Z(la_num, lb_num, an, bn),
              rat_poly_mul_general_den_Z(la_den, lb_den, am, bm),
              an, am, bn, bm) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_num_deg_Z(an, bn) - 1,
              rat_poly_general_den_deg_Z(am, bm) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_mul_general_num_Z(la_num, lb_num, an, bn),
              rat_poly_mul_general_den_Z(la_den, lb_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
*/
;

void rat_poly_square_general(struct rat_poly_binary_workspace *ws,
                             struct rat_poly *out,
                             struct rat_poly *a)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den an am la_num la_den
    Require ws != 0 && out != 0 && a != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_mul_general_call_ready_Z
              (la_num, la_den, la_num, la_den, an, am, an, am) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg, an, am) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg, an, am) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               an + an - 1, am + am - 1) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den)
    Ensure rat_poly_mul_general_spec_R
             (la_num, la_den, la_num, la_den,
              rat_poly_mul_general_num_Z(la_num, la_num, an, an),
              rat_poly_mul_general_den_Z(la_den, la_den, am, am),
              an, am, an, am) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              an + an - 1, am + am - 1,
              rat_poly_mul_general_num_Z(la_num, la_num, an, an),
              rat_poly_mul_general_den_Z(la_den, la_den, am, am)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              an, am, la_num, la_den) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              an, am, la_num, la_den) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den)
*/
;

void rat_poly_div_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With lhs_num lhs_den old_lhs_num_deg old_lhs_den_deg
         rhs_num rhs_den old_rhs_num_deg old_rhs_den_deg
         out_num out_den old_out_num_deg old_out_den_deg
         a_num a_den b_num b_den an am bn bm
         la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            &(ws->lhs) != 0 && &(ws->rhs) != 0 &&
            rat_poly_div_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_store_undef_Z
              (&(ws->lhs), lhs_num, lhs_den,
               old_lhs_num_deg, old_lhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (&(ws->rhs), rhs_num, rhs_den,
               old_rhs_num_deg, old_rhs_den_deg,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_store_undef_Z
              (out, out_num, out_den,
               old_out_num_deg, old_out_den_deg,
               rat_poly_general_num_deg_Z(an, bn) +
                 rat_poly_general_den_deg_Z(am, bm) - 1,
               rat_poly_general_den_deg_Z(am, bm) +
                 rat_poly_general_num_deg_Z(an, bn) - 1) *
            rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
            rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
    Ensure rat_poly_div_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_div_general_num_Z(la_num, lb_den, an, am, bn, bm),
              rat_poly_div_general_den_Z(la_den, lb_num, an, am, bn, bm),
              an, am, bn, bm) &&
           rat_poly_store_Z
             (out, out_num, out_den,
              rat_poly_general_num_deg_Z(an, bn) +
                rat_poly_general_den_deg_Z(am, bm) - 1,
              rat_poly_general_den_deg_Z(am, bm) +
                rat_poly_general_num_deg_Z(an, bn) - 1,
              rat_poly_div_general_num_Z(la_num, lb_den, an, am, bn, bm),
              rat_poly_div_general_den_Z(la_den, lb_num, an, am, bn, bm)) *
           rat_poly_store_Z
             (&(ws->lhs), lhs_num, lhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(la_num, an, bn),
              rat_poly_general_pad_den_Z(la_den, am, bm)) *
           rat_poly_store_Z
             (&(ws->rhs), rhs_num, rhs_den,
              rat_poly_general_num_deg_Z(an, bn),
              rat_poly_general_den_deg_Z(am, bm),
              rat_poly_general_pad_num_Z(lb_num, an, bn),
              rat_poly_general_pad_den_Z(lb_den, am, bm)) *
           rat_poly_store_Z(a, a_num, a_den, an, am, la_num, la_den) *
           rat_poly_store_Z(b, b_num, b_den, bn, bm, lb_num, lb_den)
*/
;
