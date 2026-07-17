/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.ellipse_frame_lib */

/*@ Extern Coq (rat_poly_store_value_exists_Z :
                  Z -> Z -> Z -> list Z -> list Z -> Assertion)
               (rat_poly_undef_exists_Z : Z -> Z -> Z -> Assertion)
               (rat_poly_binary_workspace_core_undef_exists_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_poly_binary_workspace_tmp_undef_exists_Z :
                  Z -> Z -> Z -> Z -> Assertion)
               (rat_poly_binary_workspace_core_store_exists_Z : Z -> Assertion)
               (rat_poly_binary_workspace_tmp_store_exists_Z : Z -> Assertion)
               (poly_neg_Z : list Z -> list Z)
               (poly_pad_Z : list Z -> Z -> list Z)
               (rat_poly_neg_call_ready_Z :
                  list Z -> list Z -> Z -> Z -> Prop)
               (rat_poly_neg_spec_R :
                  list Z -> list Z -> list Z -> list Z -> Prop)
               (rat_poly_pad_call_ready_Z :
                  list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_pad_spec_R :
                  list Z -> list Z -> Z -> Z ->
                  list Z -> list Z -> Prop)
               (rat_poly_general_num_deg_Z : Z -> Z -> Z)
               (rat_poly_general_den_deg_Z : Z -> Z -> Z)
               (rat_poly_add_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
               (rat_poly_sub_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
               (rat_poly_mul_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
               (rat_poly_square_general_call_ready_Z :
                  list Z -> list Z -> Z -> Z -> Prop)
               (rat_poly_div_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> Prop)
               (rat_poly_add_general_spec_R :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_sub_general_spec_R :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_mul_general_spec_R :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_square_general_spec_R :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Prop)
               (rat_poly_div_general_spec_R :
                  list Z -> list Z -> list Z -> list Z ->
                  list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_add_general_num_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_add_general_den_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_sub_general_num_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_sub_general_den_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_mul_general_num_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_mul_general_den_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_square_general_num_deg_Z : Z -> Z -> Z)
               (rat_poly_square_general_den_deg_Z : Z -> Z -> Z)
               (rat_poly_div_general_num_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_div_general_den_deg_Z : Z -> Z -> Z -> Z -> Z)
               (rat_poly_add_general_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> list Z)
               (rat_poly_add_general_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_sub_general_num_Z :
                  list Z -> list Z -> list Z -> list Z ->
                  Z -> Z -> Z -> Z -> list Z)
               (rat_poly_sub_general_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_mul_general_num_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_mul_general_den_Z :
                  list Z -> list Z -> Z -> Z -> list Z)
               (rat_poly_div_general_num_Z :
                  list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
               (rat_poly_div_general_den_Z :
                  list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
*/

struct rat_poly;
struct rat_poly_binary_workspace;

void rat_poly_neg(struct rat_poly *out, struct rat_poly *a)
/*@ With an am la_num la_den
    Require out != 0 && a != 0 &&
            rat_poly_neg_call_ready_Z(la_num, la_den, an, am) &&
            rat_poly_undef_exists_Z(out, an, am) *
            rat_poly_store_value_exists_Z(a, an, am, la_num, la_den)
    Ensure rat_poly_neg_spec_R
             (la_num, la_den, poly_neg_Z(la_num), la_den) &&
           rat_poly_store_value_exists_Z
             (out, an, am, poly_neg_Z(la_num), la_den) *
           rat_poly_store_value_exists_Z(a, an, am, la_num, la_den)
*/
;

void rat_poly_pad(struct rat_poly *out, struct rat_poly *a,
                  int target_num_deg, int target_den_deg)
/*@ With an am la_num la_den
    Require out != 0 && a != 0 &&
            rat_poly_pad_call_ready_Z
              (la_num, la_den, an, am, target_num_deg, target_den_deg) &&
            rat_poly_undef_exists_Z(out, target_num_deg, target_den_deg) *
            rat_poly_store_value_exists_Z(a, an, am, la_num, la_den)
    Ensure rat_poly_pad_spec_R
             (la_num, la_den, target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) &&
           rat_poly_store_value_exists_Z
             (out, target_num_deg, target_den_deg,
              poly_pad_Z(la_num, target_num_deg),
              poly_pad_Z(la_den, target_den_deg)) *
           rat_poly_store_value_exists_Z(a, an, am, la_num, la_den)
*/
;

void rat_poly_add_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With an am bn bm la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            rat_poly_add_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (ws,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm),
               rat_poly_add_general_num_deg_Z(an, am, bn, bm)) *
            rat_poly_undef_exists_Z
              (out,
               rat_poly_add_general_num_deg_Z(an, am, bn, bm),
               rat_poly_add_general_den_deg_Z(an, am, bn, bm)) *
            rat_poly_store_value_exists_Z(a, an, am, la_num, la_den) *
            rat_poly_store_value_exists_Z(b, bn, bm, lb_num, lb_den)
    Ensure rat_poly_add_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_add_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_add_general_den_Z(la_den, lb_den, am, bm),
              an, am, bn, bm) &&
           rat_poly_store_value_exists_Z
             (out,
              rat_poly_add_general_num_deg_Z(an, am, bn, bm),
              rat_poly_add_general_den_deg_Z(an, am, bn, bm),
              rat_poly_add_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_add_general_den_Z(la_den, lb_den, am, bm)) *
           rat_poly_store_value_exists_Z(a, an, am, la_num, la_den) *
           rat_poly_store_value_exists_Z(b, bn, bm, lb_num, lb_den) *
           rat_poly_binary_workspace_tmp_store_exists_Z(ws)
*/
;

void rat_poly_sub_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With an am bn bm la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            rat_poly_sub_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_binary_workspace_tmp_undef_exists_Z
              (ws,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm),
               rat_poly_sub_general_num_deg_Z(an, am, bn, bm)) *
            rat_poly_undef_exists_Z
              (out,
               rat_poly_sub_general_num_deg_Z(an, am, bn, bm),
               rat_poly_sub_general_den_deg_Z(an, am, bn, bm)) *
            rat_poly_store_value_exists_Z(a, an, am, la_num, la_den) *
            rat_poly_store_value_exists_Z(b, bn, bm, lb_num, lb_den)
    Ensure rat_poly_sub_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_sub_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_sub_general_den_Z(la_den, lb_den, am, bm),
              an, am, bn, bm) &&
           rat_poly_store_value_exists_Z
             (out,
              rat_poly_sub_general_num_deg_Z(an, am, bn, bm),
              rat_poly_sub_general_den_deg_Z(an, am, bn, bm),
              rat_poly_sub_general_num_Z
                (la_num, la_den, lb_num, lb_den, an, am, bn, bm),
              rat_poly_sub_general_den_Z(la_den, lb_den, am, bm)) *
           rat_poly_store_value_exists_Z(a, an, am, la_num, la_den) *
           rat_poly_store_value_exists_Z(b, bn, bm, lb_num, lb_den) *
           rat_poly_binary_workspace_tmp_store_exists_Z(ws)
*/
;

void rat_poly_mul_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With an am bn bm la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            rat_poly_mul_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_binary_workspace_core_undef_exists_Z
              (ws,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_undef_exists_Z
              (out,
               rat_poly_mul_general_num_deg_Z(an, am, bn, bm),
               rat_poly_mul_general_den_deg_Z(an, am, bn, bm)) *
            rat_poly_store_value_exists_Z(a, an, am, la_num, la_den) *
            rat_poly_store_value_exists_Z(b, bn, bm, lb_num, lb_den)
    Ensure rat_poly_mul_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_mul_general_num_Z(la_num, lb_num, an, bn),
              rat_poly_mul_general_den_Z(la_den, lb_den, am, bm),
              an, am, bn, bm) &&
           rat_poly_store_value_exists_Z
             (out,
              rat_poly_mul_general_num_deg_Z(an, am, bn, bm),
              rat_poly_mul_general_den_deg_Z(an, am, bn, bm),
              rat_poly_mul_general_num_Z(la_num, lb_num, an, bn),
              rat_poly_mul_general_den_Z(la_den, lb_den, am, bm)) *
           rat_poly_store_value_exists_Z(a, an, am, la_num, la_den) *
           rat_poly_store_value_exists_Z(b, bn, bm, lb_num, lb_den) *
           rat_poly_binary_workspace_core_store_exists_Z(ws)
*/
;

void rat_poly_square_general(struct rat_poly_binary_workspace *ws,
                             struct rat_poly *out,
                             struct rat_poly *a)
/*@ With an am la_num la_den
    Require ws != 0 && out != 0 && a != 0 &&
            rat_poly_square_general_call_ready_Z
              (la_num, la_den, an, am) &&
            rat_poly_binary_workspace_core_undef_exists_Z
              (ws, an, am) *
            rat_poly_undef_exists_Z
              (out,
               rat_poly_square_general_num_deg_Z(an, am),
               rat_poly_square_general_den_deg_Z(an, am)) *
            rat_poly_store_value_exists_Z(a, an, am, la_num, la_den)
    Ensure rat_poly_square_general_spec_R
             (la_num, la_den,
              rat_poly_mul_general_num_Z(la_num, la_num, an, an),
              rat_poly_mul_general_den_Z(la_den, la_den, am, am),
              an, am) &&
           rat_poly_store_value_exists_Z
             (out,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am),
              rat_poly_mul_general_num_Z(la_num, la_num, an, an),
              rat_poly_mul_general_den_Z(la_den, la_den, am, am)) *
           rat_poly_store_value_exists_Z(a, an, am, la_num, la_den) *
           rat_poly_binary_workspace_core_store_exists_Z(ws)
*/
;

void rat_poly_div_general(struct rat_poly_binary_workspace *ws,
                          struct rat_poly *out,
                          struct rat_poly *a,
                          struct rat_poly *b)
/*@ With an am bn bm la_num la_den lb_num lb_den
    Require ws != 0 && out != 0 && a != 0 && b != 0 &&
            rat_poly_div_general_call_ready_Z
              (la_num, la_den, lb_num, lb_den, an, am, bn, bm) &&
            rat_poly_binary_workspace_core_undef_exists_Z
              (ws,
               rat_poly_general_num_deg_Z(an, bn),
               rat_poly_general_den_deg_Z(am, bm)) *
            rat_poly_undef_exists_Z
              (out,
               rat_poly_div_general_num_deg_Z(an, am, bn, bm),
               rat_poly_div_general_den_deg_Z(an, am, bn, bm)) *
            rat_poly_store_value_exists_Z(a, an, am, la_num, la_den) *
            rat_poly_store_value_exists_Z(b, bn, bm, lb_num, lb_den)
    Ensure rat_poly_div_general_spec_R
             (la_num, la_den, lb_num, lb_den,
              rat_poly_div_general_num_Z(la_num, lb_den, an, am, bn, bm),
              rat_poly_div_general_den_Z(la_den, lb_num, an, am, bn, bm),
              an, am, bn, bm) &&
           rat_poly_store_value_exists_Z
             (out,
              rat_poly_div_general_num_deg_Z(an, am, bn, bm),
              rat_poly_div_general_den_deg_Z(an, am, bn, bm),
              rat_poly_div_general_num_Z(la_num, lb_den, an, am, bn, bm),
              rat_poly_div_general_den_Z(la_den, lb_num, an, am, bn, bm)) *
           rat_poly_store_value_exists_Z(a, an, am, la_num, la_den) *
           rat_poly_store_value_exists_Z(b, bn, bm, lb_num, lb_den) *
           rat_poly_binary_workspace_core_store_exists_Z(ws)
*/
;
