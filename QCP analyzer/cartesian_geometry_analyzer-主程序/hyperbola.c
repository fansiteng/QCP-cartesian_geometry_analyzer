#include "int_array_def.h"
#include "rat_poly_extra_iface.h"
#include "rat_geo_def.h"
#include "rat_poly_ops.h"

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_LLM.cartesian_geometry_analyzer.hyperbola_frame_lib */
/*@ Extern Coq (rat_hyperbola_param_input_resources_Z :
                  Z -> Z -> Z -> Z -> Assertion)
               (rat_poly_store_exists_Z :
                  Z -> Assertion)
               (rat_poly_undef_exists_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_poly_store_value_exists_Z :
                  Z -> Z -> Z -> list Z -> list Z -> Assertion)
               (rat_poly_binary_workspace_core_undef_exists_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_poly_square_general_call_ready_Z :
                  list Z -> list Z -> Z -> Z -> Prop)
               (rat_poly_add_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_sub_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_mul_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_div_general_call_ready_Z :
                  list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
               (rat_poly_binary_workspace_tmp_undef_exists_Z :
                  Z -> Z -> Z -> Z -> Assertion)
               (rat_poly_general_num_deg_Z :
                  Z -> Z -> Z)
               (rat_poly_general_den_deg_Z :
                  Z -> Z -> Z)
               (rat_poly_square_general_num_deg_Z :
                  Z -> Z -> Z)
               (rat_poly_square_general_den_deg_Z :
                  Z -> Z -> Z)
               (hyperbola_alpha_num_deg_Z :
                  Z -> Z -> Z)
               (hyperbola_alpha_den_deg_Z :
                  Z -> Z -> Z)
               (hyperbola_beta_num_deg_Z :
                  Z -> Z -> Z)
               (hyperbola_beta_den_deg_Z :
                  Z -> Z -> Z)
               (rat_poly_add_general_num_deg_Z :
                  Z -> Z -> Z -> Z -> Z)
               (rat_poly_add_general_den_deg_Z :
                  Z -> Z -> Z -> Z -> Z)
               (rat_poly_sub_general_num_deg_Z :
                  Z -> Z -> Z -> Z -> Z)
               (rat_poly_sub_general_den_deg_Z :
                  Z -> Z -> Z -> Z -> Z)
               (rat_poly_mul_general_num_deg_Z :
                  Z -> Z -> Z -> Z -> Z)
               (rat_poly_mul_general_den_deg_Z :
                  Z -> Z -> Z -> Z -> Z)
               (rat_poly_div_general_num_deg_Z :
                  Z -> Z -> Z -> Z -> Z)
               (rat_poly_div_general_den_deg_Z :
                  Z -> Z -> Z -> Z -> Z)
               (rat_hyperbola_param_after_square_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_after_pm_t2_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_after_two_t_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_hyperbola_param_after_alpha_beta_Z :
                  Z -> Assertion)
               (rat_hyperbola_param_after_scale_mul_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_after_x_mul_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_after_x_shift_Z :
                  Z -> Assertion)
               (rat_hyperbola_param_after_out_x_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_after_y_mul_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_param_after_y_shift_Z :
                  Z -> Assertion)
               (rat_hyperbola_param_after_out_y_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_missed_point_input_resources_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_missed_point_after_mul_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_missed_point_after_sub_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_conic_input_resources_Z :
                  Z -> Z -> Z -> Assertion)
               (rat_hyperbola_conic_raw_pre_resources_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_dir_norm_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_dir_norm2_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_dot_mul_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_neg_dot_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_conic_after_cross_mul_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_cross_sub_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_before_raw_a_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_raw_a_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_before_raw_b_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_raw_b_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_before_raw_c_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_raw_c_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_raw_d_inputs_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_conic_after_raw_d_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_after_raw_e_inputs_Z :
                  Z -> Z -> Assertion)
               (rat_hyperbola_conic_after_raw_e_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_before_raw_f_inputs_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_result_Z :
                  Z -> Assertion)
               (rat_hyperbola_conic_coeffs_raw_ready_Z :
                  Z -> Assertion) */

/*
 * Hyperbola model:
 *
 *   U = real_scale * (dir_x, dir_y)
 *   V = imag_scale * (-dir_y, dir_x)
 *   P = center + alpha U + beta V
 *   alpha^2 - beta^2 = 1
 *
 * Rational single-parameter form:
 *
 *   alpha = (1 + t^2) / (1 - t^2)
 *   beta  = 2t / (1 - t^2)
 *
 * The parameter values satisfying 1 - t^2 = 0 are excluded.  The caller
 * supplies constant rational polynomials one=1 and two=2 because this library
 * does not allocate coefficient buffers.
 */

struct rat_hyperbola rat_hyperbola_make(struct rat_point center,
                                        struct rat_poly real_scale,
                                        struct rat_poly imag_scale,
                                        struct rat_poly dir_x,
                                        struct rat_poly dir_y)
{
  struct rat_hyperbola h;
  h.center = center;
  h.real_scale = real_scale;
  h.imag_scale = imag_scale;
  h.dir_x = dir_x;
  h.dir_y = dir_y;
  return h;
}

void rat_hyperbola_param_point_impl(struct rat_hyperbola_param_workspace *ws,
                                    struct rat_hyperbola *h,
                                    struct rat_poly *t,
                                    struct rat_poly *one,
                                    struct rat_poly *two)
/*@
  With an am
       cx_num cx_den cy_num cy_den
       real_num real_den imag_num imag_den
       dir_x_num dir_x_den dir_y_num dir_y_den
       t_num t_den one_num one_den two_num two_den
  Require ws != 0 && h != 0 && t != 0 && one != 0 && two != 0 &&
          &(h->center) != 0 &&
          &(h->center.x) != 0 && &(h->center.y) != 0 &&
          &(h->real_scale) != 0 && &(h->imag_scale) != 0 &&
          &(h->dir_x) != 0 && &(h->dir_y) != 0 &&
          &(ws->out.x) != 0 && &(ws->out.y) != 0 &&
          &(ws->t2) != 0 && &(ws->one_plus_t2) != 0 &&
          &(ws->one_minus_t2) != 0 && &(ws->two_t) != 0 &&
          &(ws->alpha) != 0 && &(ws->beta) != 0 &&
          &(ws->real_alpha) != 0 && &(ws->imag_beta) != 0 &&
          &(ws->real_x) != 0 && &(ws->imag_x) != 0 &&
          &(ws->real_y) != 0 && &(ws->imag_y) != 0 &&
          &(ws->x_shift) != 0 && &(ws->y_shift) != 0 &&
          &(ws->op_t2) != 0 && &(ws->op_one_plus_t2) != 0 &&
          &(ws->op_one_minus_t2) != 0 && &(ws->op_two_t) != 0 &&
          &(ws->op_alpha) != 0 && &(ws->op_beta) != 0 &&
          &(ws->op_real_alpha) != 0 && &(ws->op_imag_beta) != 0 &&
          &(ws->op_real_x) != 0 && &(ws->op_imag_x) != 0 &&
          &(ws->op_x_shift) != 0 && &(ws->op_out_x) != 0 &&
          &(ws->op_real_y) != 0 && &(ws->op_imag_y) != 0 &&
          &(ws->op_y_shift) != 0 && &(ws->op_out_y) != 0 &&
          rat_poly_square_general_call_ready_Z
            (t_num, t_den, an, am) &&
          rat_poly_store_value_exists_Z(&(h->center.x), an, am, cx_num, cx_den) *
          rat_poly_store_value_exists_Z(&(h->center.y), an, am, cy_num, cy_den) *
          rat_poly_store_value_exists_Z(&(h->real_scale), an, am, real_num, real_den) *
          rat_poly_store_value_exists_Z(&(h->imag_scale), an, am, imag_num, imag_den) *
          rat_poly_store_value_exists_Z(&(h->dir_x), an, am, dir_x_num, dir_x_den) *
          rat_poly_store_value_exists_Z(&(h->dir_y), an, am, dir_y_num, dir_y_den) *
          rat_poly_store_value_exists_Z(t, an, am, t_num, t_den) *
          rat_poly_store_value_exists_Z(one, an, am, one_num, one_den) *
          rat_poly_store_value_exists_Z(two, an, am, two_num, two_den)
  Ensure emp
*/
{
  /*@ Assert
        rat_poly_store_value_exists_Z(t, an, am, t_num, t_den) *
        rat_poly_store_value_exists_Z(one, an, am, one_num, one_den) *
        rat_poly_store_value_exists_Z(two, an, am, two_num, two_den) *
        rat_poly_undef_exists_Z
          (&(ws->t2),
           rat_poly_square_general_num_deg_Z(an, am),
           rat_poly_square_general_den_deg_Z(an, am)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_t2),
           an, am)
  */
  rat_poly_square_general(&(ws->op_t2), &(ws->t2), t);
  /*@ Assert
        rat_poly_add_general_call_ready_Z
          (one_num, one_den,
           rat_poly_mul_general_num_Z(t_num, t_num, an, an),
           rat_poly_mul_general_den_Z(t_den, t_den, am, am),
           an, am,
           rat_poly_square_general_num_deg_Z(an, am),
           rat_poly_square_general_den_deg_Z(an, am)) &&
        rat_poly_sub_general_call_ready_Z
          (one_num, one_den,
           rat_poly_mul_general_num_Z(t_num, t_num, an, an),
           rat_poly_mul_general_den_Z(t_den, t_den, am, am),
           an, am,
           rat_poly_square_general_num_deg_Z(an, am),
           rat_poly_square_general_den_deg_Z(an, am)) &&
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_one_plus_t2),
           rat_poly_general_num_deg_Z(an, rat_poly_square_general_num_deg_Z(an, am)),
           rat_poly_general_den_deg_Z(am, rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_add_general_num_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_one_minus_t2),
           rat_poly_general_num_deg_Z(an, rat_poly_square_general_num_deg_Z(an, am)),
           rat_poly_general_den_deg_Z(am, rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_num_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am))) *
        rat_poly_undef_exists_Z
          (&(ws->one_plus_t2),
           rat_poly_add_general_num_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_add_general_den_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am))) *
        rat_poly_undef_exists_Z
          (&(ws->one_minus_t2),
           rat_poly_sub_general_num_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_den_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am))) *
        rat_poly_store_value_exists_Z(one, an, am, one_num, one_den) *
        rat_poly_store_value_exists_Z
          (&(ws->t2),
           rat_poly_square_general_num_deg_Z(an, am),
           rat_poly_square_general_den_deg_Z(an, am),
           rat_poly_mul_general_num_Z(t_num, t_num, an, an),
           rat_poly_mul_general_den_Z(t_den, t_den, am, am))
  */
  rat_poly_add_general(&(ws->op_one_plus_t2),
                       &(ws->one_plus_t2), one, &(ws->t2));
  rat_poly_sub_general(&(ws->op_one_minus_t2),
                       &(ws->one_minus_t2), one, &(ws->t2));

  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (two_num, two_den, t_num, t_den, an, am, an, am) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_two_t),
           rat_poly_general_num_deg_Z(an, an),
           rat_poly_general_den_deg_Z(am, am)) *
        rat_poly_undef_exists_Z
          (&(ws->two_t),
           rat_poly_mul_general_num_deg_Z(an, am, an, am),
           rat_poly_mul_general_den_deg_Z(an, am, an, am)) *
        rat_poly_store_value_exists_Z(two, an, am, two_num, two_den) *
        rat_poly_store_value_exists_Z(t, an, am, t_num, t_den)
  */
  rat_poly_mul_general(&(ws->op_two_t), &(ws->two_t), two, t);
  /*@ Assert
        rat_poly_div_general_call_ready_Z
          (
           rat_poly_sub_general_num_Z
              (one_num, one_den,
               rat_poly_mul_general_num_Z(t_num, t_num, an, an),
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_den_Z
             (one_den,
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              am,
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_add_general_num_Z
             (one_num, one_den,
              rat_poly_mul_general_num_Z(t_num, t_num, an, an),
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_add_general_den_Z
             (one_den,
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              am,
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_add_general_num_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_add_general_den_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_num_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_den_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am))) &&
        rat_poly_div_general_call_ready_Z
          (rat_poly_sub_general_num_Z
             (one_num, one_den,
              rat_poly_mul_general_num_Z(t_num, t_num, an, an),
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_den_Z
             (one_den,
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              am,
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_mul_general_num_Z(two_num, t_num, an, an),
           rat_poly_mul_general_den_Z(two_den, t_den, am, am),
           rat_poly_sub_general_num_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_den_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_mul_general_num_deg_Z(an, am, an, am),
           rat_poly_mul_general_den_deg_Z(an, am, an, am)) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_alpha),
           rat_poly_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_general_den_deg_Z
             (rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)))) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_beta),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z(an, am, an, am),
              rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z(an, am, an, am),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)))) *
        rat_poly_undef_exists_Z
          (&(ws->alpha),
           rat_poly_div_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)))) *
        rat_poly_undef_exists_Z
          (&(ws->beta),
           rat_poly_div_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z(an, am, an, am),
              rat_poly_mul_general_den_deg_Z(an, am, an, am),
              rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z(an, am, an, am),
              rat_poly_mul_general_den_deg_Z(an, am, an, am),
              rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)))) *
        rat_poly_store_value_exists_Z
          (&(ws->one_plus_t2),
           rat_poly_add_general_num_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_add_general_den_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_add_general_num_Z
             (one_num, one_den,
              rat_poly_mul_general_num_Z(t_num, t_num, an, an),
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_add_general_den_Z
             (one_den,
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              am,
              rat_poly_square_general_den_deg_Z(an, am))) *
        rat_poly_store_value_exists_Z
          (&(ws->one_minus_t2),
           rat_poly_sub_general_num_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_den_deg_Z
             (an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_num_Z
             (one_num, one_den,
              rat_poly_mul_general_num_Z(t_num, t_num, an, an),
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              an, am,
              rat_poly_square_general_num_deg_Z(an, am),
              rat_poly_square_general_den_deg_Z(an, am)),
           rat_poly_sub_general_den_Z
             (one_den,
              rat_poly_mul_general_den_Z(t_den, t_den, am, am),
              am,
              rat_poly_square_general_den_deg_Z(an, am))) *
        rat_poly_store_value_exists_Z
          (&(ws->two_t),
           rat_poly_mul_general_num_deg_Z(an, am, an, am),
           rat_poly_mul_general_den_deg_Z(an, am, an, am),
           rat_poly_mul_general_num_Z(two_num, t_num, an, an),
           rat_poly_mul_general_den_Z(two_den, t_den, am, am))
  */
  rat_poly_div_general(&(ws->op_alpha),
                       &(ws->alpha), &(ws->one_minus_t2), &(ws->one_plus_t2));
  rat_poly_div_general(&(ws->op_beta),
                       &(ws->beta), &(ws->two_t), &(ws->one_minus_t2));

  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (rat_poly_div_general_num_Z
             (rat_poly_sub_general_num_Z
                (one_num, one_den,
                 rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                 rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_Z
                (one_den,
                 rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 am,
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_div_general_den_Z
             (rat_poly_sub_general_den_Z
                (one_den,
                 rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 am,
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_Z
                (one_num, one_den,
                 rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                 rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           real_num, real_den,
           rat_poly_div_general_num_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           an, am) &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_div_general_num_Z
             (rat_poly_mul_general_num_Z(two_num, t_num, an, an),
              rat_poly_sub_general_den_Z
                (one_den,
                 rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 am,
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_mul_general_num_deg_Z(an, am, an, am),
              rat_poly_mul_general_den_deg_Z(an, am, an, am),
              rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_div_general_den_Z
             (rat_poly_mul_general_den_Z(two_den, t_den, am, am),
              rat_poly_sub_general_num_Z
                (one_num, one_den,
                 rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                 rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_mul_general_num_deg_Z(an, am, an, am),
              rat_poly_mul_general_den_deg_Z(an, am, an, am),
              rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           imag_num, imag_den,
           rat_poly_div_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z(an, am, an, am),
              rat_poly_mul_general_den_deg_Z(an, am, an, am),
              rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_div_general_den_deg_Z
             (rat_poly_mul_general_num_deg_Z(an, am, an, am),
              rat_poly_mul_general_den_deg_Z(an, am, an, am),
              rat_poly_sub_general_num_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           an, am) &&
        rat_poly_undef_exists_Z(&(ws->real_alpha),
          rat_poly_mul_general_num_deg_Z
            (rat_poly_div_general_num_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             an, am),
          rat_poly_mul_general_den_deg_Z
            (rat_poly_div_general_num_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             an, am)) *
        rat_poly_undef_exists_Z(&(ws->imag_beta),
          rat_poly_mul_general_num_deg_Z
            (rat_poly_div_general_num_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             an, am),
          rat_poly_mul_general_den_deg_Z
            (rat_poly_div_general_num_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             an, am)) *
        rat_poly_binary_workspace_core_undef_exists_Z(&(ws->op_real_alpha),
          rat_poly_general_num_deg_Z
            (rat_poly_div_general_num_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             an),
          rat_poly_general_den_deg_Z
            (rat_poly_div_general_den_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             am)) *
        rat_poly_binary_workspace_core_undef_exists_Z(&(ws->op_imag_beta),
          rat_poly_general_num_deg_Z
            (rat_poly_div_general_num_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             an),
          rat_poly_general_den_deg_Z
            (rat_poly_div_general_den_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             am)) *
        rat_poly_store_value_exists_Z(&(ws->alpha),
          rat_poly_div_general_num_deg_Z
            (rat_poly_sub_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am))),
          rat_poly_div_general_den_deg_Z
            (rat_poly_sub_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am))),
          rat_poly_div_general_num_Z
            (rat_poly_sub_general_num_Z
               (one_num, one_den,
                rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                an, am,
                rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_den_Z
               (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                am, rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am))),
          rat_poly_div_general_den_Z
            (rat_poly_sub_general_den_Z
               (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                am, rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_num_Z
               (one_num, one_den,
                rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                an, am,
                rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_add_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)))) *
        rat_poly_store_value_exists_Z(&(ws->beta),
          rat_poly_div_general_num_deg_Z
            (rat_poly_mul_general_num_deg_Z(an, am, an, am),
             rat_poly_mul_general_den_deg_Z(an, am, an, am),
             rat_poly_sub_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am))),
          rat_poly_div_general_den_deg_Z
            (rat_poly_mul_general_num_deg_Z(an, am, an, am),
             rat_poly_mul_general_den_deg_Z(an, am, an, am),
             rat_poly_sub_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am))),
          rat_poly_div_general_num_Z
            (rat_poly_mul_general_num_Z(two_num, t_num, an, an),
             rat_poly_sub_general_den_Z
               (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                am, rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_mul_general_num_deg_Z(an, am, an, am),
             rat_poly_mul_general_den_deg_Z(an, am, an, am),
             rat_poly_sub_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am))),
          rat_poly_div_general_den_Z
            (rat_poly_mul_general_den_Z(two_den, t_den, am, am),
             rat_poly_sub_general_num_Z
               (one_num, one_den,
                rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                an, am,
                rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_mul_general_num_deg_Z(an, am, an, am),
             rat_poly_mul_general_den_deg_Z(an, am, an, am),
             rat_poly_sub_general_num_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)),
             rat_poly_sub_general_den_deg_Z
               (an, am, rat_poly_square_general_num_deg_Z(an, am),
                rat_poly_square_general_den_deg_Z(an, am)))) *
        rat_poly_store_value_exists_Z(&(h->real_scale), an, am, real_num, real_den) *
        rat_poly_store_value_exists_Z(&(h->imag_scale), an, am, imag_num, imag_den)
  */
  rat_poly_mul_general(&(ws->op_real_alpha), &(ws->real_alpha),
                       &(ws->alpha), &(h->real_scale));
  rat_poly_mul_general(&(ws->op_imag_beta), &(ws->imag_beta),
                       &(ws->beta), &(h->imag_scale));

  /*@ Assert
        rat_poly_mul_general_call_ready_Z
          (rat_poly_div_general_num_Z
             (rat_poly_sub_general_num_Z
                (one_num, one_den,
                 rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                 rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_Z
                (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 am, rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_num_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_div_general_den_Z
             (rat_poly_sub_general_den_Z
                (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 am, rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_Z
                (one_num, one_den,
                 rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                 rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_num_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_num_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_add_general_den_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           dir_x_num, dir_x_den,
           rat_poly_mul_general_num_deg_Z
             (hyperbola_alpha_num_deg_Z(an, am),
              hyperbola_alpha_den_deg_Z(an, am),
              an, am),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_alpha_num_deg_Z(an, am),
              hyperbola_alpha_den_deg_Z(an, am),
              an, am),
           an, am) &&
        rat_poly_mul_general_call_ready_Z
          (rat_poly_div_general_num_Z
             (rat_poly_mul_general_num_Z(two_num, t_num, an, an),
              rat_poly_sub_general_den_Z
                (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 am, rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_mul_general_num_deg_Z(an, am, an, am),
              rat_poly_mul_general_den_deg_Z(an, am, an, am),
              rat_poly_sub_general_num_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           rat_poly_div_general_den_Z
             (rat_poly_mul_general_den_Z(two_den, t_den, am, am),
              rat_poly_sub_general_num_Z
                (one_num, one_den,
                 rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                 rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                 an, am,
                 rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_mul_general_num_deg_Z(an, am, an, am),
              rat_poly_mul_general_den_deg_Z(an, am, an, am),
              rat_poly_sub_general_num_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am)),
              rat_poly_sub_general_den_deg_Z
                (an, am, rat_poly_square_general_num_deg_Z(an, am),
                 rat_poly_square_general_den_deg_Z(an, am))),
           dir_y_num, dir_y_den,
           rat_poly_mul_general_num_deg_Z
             (hyperbola_beta_num_deg_Z(an, am),
              hyperbola_beta_den_deg_Z(an, am),
              an, am),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_beta_num_deg_Z(an, am),
              hyperbola_beta_den_deg_Z(an, am),
              an, am),
           an, am) &&
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_real_x),
           rat_poly_general_num_deg_Z
             (hyperbola_alpha_num_deg_Z(an, am), an),
           rat_poly_general_den_deg_Z
             (hyperbola_alpha_den_deg_Z(an, am), am)) *
        rat_poly_binary_workspace_core_undef_exists_Z
          (&(ws->op_imag_x),
           rat_poly_general_num_deg_Z
             (hyperbola_beta_num_deg_Z(an, am), an),
           rat_poly_general_den_deg_Z
             (hyperbola_beta_den_deg_Z(an, am), am)) *
        rat_poly_undef_exists_Z
          (&(ws->real_x),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_alpha_num_deg_Z(an, am),
              hyperbola_alpha_den_deg_Z(an, am), an, am),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_alpha_num_deg_Z(an, am),
              hyperbola_alpha_den_deg_Z(an, am), an, am)) *
        rat_poly_undef_exists_Z
          (&(ws->imag_x),
           rat_poly_mul_general_num_deg_Z
             (hyperbola_beta_num_deg_Z(an, am),
              hyperbola_beta_den_deg_Z(an, am), an, am),
           rat_poly_mul_general_den_deg_Z
             (hyperbola_beta_num_deg_Z(an, am),
              hyperbola_beta_den_deg_Z(an, am), an, am)) *
        rat_poly_store_value_exists_Z(&(ws->real_alpha),
          rat_poly_mul_general_num_deg_Z
            (hyperbola_alpha_num_deg_Z(an, am),
             hyperbola_alpha_den_deg_Z(an, am), an, am),
          rat_poly_mul_general_den_deg_Z
            (hyperbola_alpha_num_deg_Z(an, am),
             hyperbola_alpha_den_deg_Z(an, am), an, am),
          rat_poly_mul_general_num_Z
            (rat_poly_div_general_num_Z
               (rat_poly_sub_general_num_Z
                  (one_num, one_den,
                   rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                   rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   an, am,
                   rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_Z
                  (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   am, rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_Z
               (rat_poly_sub_general_den_Z
                  (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   am, rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_Z
                  (one_num, one_den,
                   rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                   rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   an, am,
                   rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_num_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             real_num, an),
          rat_poly_mul_general_den_Z
            (rat_poly_div_general_den_Z
               (rat_poly_sub_general_den_Z
                  (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   am, rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_Z
                  (one_num, one_den,
                   rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                   rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   an, am,
                   rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_num_Z
               (rat_poly_sub_general_num_Z
                  (one_num, one_den,
                   rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                   rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   an, am,
                   rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_Z
                  (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   am, rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_num_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_deg_Z
               (rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_add_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             real_den, am)) *
        rat_poly_store_value_exists_Z(&(ws->imag_beta),
          rat_poly_mul_general_num_deg_Z
            (hyperbola_beta_num_deg_Z(an, am),
             hyperbola_beta_den_deg_Z(an, am), an, am),
          rat_poly_mul_general_den_deg_Z
            (hyperbola_beta_num_deg_Z(an, am),
             hyperbola_beta_den_deg_Z(an, am), an, am),
          rat_poly_mul_general_num_Z
            (rat_poly_div_general_num_Z
               (rat_poly_mul_general_num_Z(two_num, t_num, an, an),
                rat_poly_sub_general_den_Z
                  (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   am, rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_Z
               (rat_poly_mul_general_den_Z(two_den, t_den, am, am),
                rat_poly_sub_general_num_Z
                  (one_num, one_den,
                   rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                   rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   an, am,
                   rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_num_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             imag_num, an),
          rat_poly_mul_general_den_Z
            (rat_poly_div_general_den_Z
               (rat_poly_mul_general_den_Z(two_den, t_den, am, am),
                rat_poly_sub_general_num_Z
                  (one_num, one_den,
                   rat_poly_mul_general_num_Z(t_num, t_num, an, an),
                   rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   an, am,
                   rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_num_Z
               (rat_poly_mul_general_num_Z(two_num, t_num, an, an),
                rat_poly_sub_general_den_Z
                  (one_den, rat_poly_mul_general_den_Z(t_den, t_den, am, am),
                   am, rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_num_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             rat_poly_div_general_den_deg_Z
               (rat_poly_mul_general_num_deg_Z(an, am, an, am),
                rat_poly_mul_general_den_deg_Z(an, am, an, am),
                rat_poly_sub_general_num_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am)),
                rat_poly_sub_general_den_deg_Z
                  (an, am, rat_poly_square_general_num_deg_Z(an, am),
                   rat_poly_square_general_den_deg_Z(an, am))),
             imag_den, am)) *
        rat_poly_store_value_exists_Z(&(h->dir_x), an, am, dir_x_num, dir_x_den) *
        rat_poly_store_value_exists_Z(&(h->dir_y), an, am, dir_y_num, dir_y_den) *
        rat_poly_undef_exists_Z(&(ws->x_shift),
          rat_poly_sub_general_num_deg_Z
            (rat_poly_mul_general_num_deg_Z
               (hyperbola_alpha_num_deg_Z(an, am),
                hyperbola_alpha_den_deg_Z(an, am), an, am),
             rat_poly_mul_general_den_deg_Z
               (hyperbola_alpha_num_deg_Z(an, am),
                hyperbola_alpha_den_deg_Z(an, am), an, am),
             rat_poly_mul_general_num_deg_Z
               (hyperbola_beta_num_deg_Z(an, am),
                hyperbola_beta_den_deg_Z(an, am), an, am),
             rat_poly_mul_general_den_deg_Z
               (hyperbola_beta_num_deg_Z(an, am),
                hyperbola_beta_den_deg_Z(an, am), an, am)),
          rat_poly_sub_general_den_deg_Z
            (rat_poly_mul_general_num_deg_Z
               (hyperbola_alpha_num_deg_Z(an, am),
                hyperbola_alpha_den_deg_Z(an, am), an, am),
             rat_poly_mul_general_den_deg_Z
               (hyperbola_alpha_num_deg_Z(an, am),
                hyperbola_alpha_den_deg_Z(an, am), an, am),
             rat_poly_mul_general_num_deg_Z
               (hyperbola_beta_num_deg_Z(an, am),
                hyperbola_beta_den_deg_Z(an, am), an, am),
             rat_poly_mul_general_den_deg_Z
               (hyperbola_beta_num_deg_Z(an, am),
                hyperbola_beta_den_deg_Z(an, am), an, am))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_x_shift),
           rat_poly_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (hyperbola_alpha_num_deg_Z(an, am),
                 hyperbola_alpha_den_deg_Z(an, am), an, am),
              rat_poly_mul_general_num_deg_Z
                (hyperbola_beta_num_deg_Z(an, am),
                 hyperbola_beta_den_deg_Z(an, am), an, am)),
           rat_poly_general_den_deg_Z
             (rat_poly_mul_general_den_deg_Z
                (hyperbola_alpha_num_deg_Z(an, am),
                 hyperbola_alpha_den_deg_Z(an, am), an, am),
              rat_poly_mul_general_den_deg_Z
                (hyperbola_beta_num_deg_Z(an, am),
                 hyperbola_beta_den_deg_Z(an, am), an, am)),
           rat_poly_sub_general_num_deg_Z
             (rat_poly_mul_general_num_deg_Z
                (hyperbola_alpha_num_deg_Z(an, am),
                 hyperbola_alpha_den_deg_Z(an, am), an, am),
              rat_poly_mul_general_den_deg_Z
                (hyperbola_alpha_num_deg_Z(an, am),
                 hyperbola_alpha_den_deg_Z(an, am), an, am),
              rat_poly_mul_general_num_deg_Z
                (hyperbola_beta_num_deg_Z(an, am),
                 hyperbola_beta_den_deg_Z(an, am), an, am),
              rat_poly_mul_general_den_deg_Z
                (hyperbola_beta_num_deg_Z(an, am),
                 hyperbola_beta_den_deg_Z(an, am), an, am))) *
        rat_poly_undef_exists_Z(&(ws->out.x),
          rat_poly_add_general_num_deg_Z
            (an, am,
             rat_poly_sub_general_num_deg_Z
               (rat_poly_mul_general_num_deg_Z
                  (hyperbola_alpha_num_deg_Z(an, am),
                   hyperbola_alpha_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_den_deg_Z
                  (hyperbola_alpha_num_deg_Z(an, am),
                   hyperbola_alpha_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_num_deg_Z
                  (hyperbola_beta_num_deg_Z(an, am),
                   hyperbola_beta_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_den_deg_Z
                  (hyperbola_beta_num_deg_Z(an, am),
                   hyperbola_beta_den_deg_Z(an, am), an, am)),
             rat_poly_sub_general_den_deg_Z
               (rat_poly_mul_general_num_deg_Z
                  (hyperbola_alpha_num_deg_Z(an, am),
                   hyperbola_alpha_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_den_deg_Z
                  (hyperbola_alpha_num_deg_Z(an, am),
                   hyperbola_alpha_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_num_deg_Z
                  (hyperbola_beta_num_deg_Z(an, am),
                   hyperbola_beta_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_den_deg_Z
                  (hyperbola_beta_num_deg_Z(an, am),
                   hyperbola_beta_den_deg_Z(an, am), an, am))),
          rat_poly_add_general_den_deg_Z
            (an, am,
             rat_poly_sub_general_num_deg_Z
               (rat_poly_mul_general_num_deg_Z
                  (hyperbola_alpha_num_deg_Z(an, am),
                   hyperbola_alpha_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_den_deg_Z
                  (hyperbola_alpha_num_deg_Z(an, am),
                   hyperbola_alpha_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_num_deg_Z
                  (hyperbola_beta_num_deg_Z(an, am),
                   hyperbola_beta_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_den_deg_Z
                  (hyperbola_beta_num_deg_Z(an, am),
                   hyperbola_beta_den_deg_Z(an, am), an, am)),
             rat_poly_sub_general_den_deg_Z
               (rat_poly_mul_general_num_deg_Z
                  (hyperbola_alpha_num_deg_Z(an, am),
                   hyperbola_alpha_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_den_deg_Z
                  (hyperbola_alpha_num_deg_Z(an, am),
                   hyperbola_alpha_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_num_deg_Z
                  (hyperbola_beta_num_deg_Z(an, am),
                   hyperbola_beta_den_deg_Z(an, am), an, am),
                rat_poly_mul_general_den_deg_Z
                  (hyperbola_beta_num_deg_Z(an, am),
                   hyperbola_beta_den_deg_Z(an, am), an, am)))) *
        rat_poly_binary_workspace_tmp_undef_exists_Z
          (&(ws->op_out_x),
           rat_poly_general_num_deg_Z
             (an,
              rat_poly_sub_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (hyperbola_alpha_num_deg_Z(an, am),
                    hyperbola_alpha_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_den_deg_Z
                   (hyperbola_alpha_num_deg_Z(an, am),
                    hyperbola_alpha_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_num_deg_Z
                   (hyperbola_beta_num_deg_Z(an, am),
                    hyperbola_beta_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_den_deg_Z
                   (hyperbola_beta_num_deg_Z(an, am),
                    hyperbola_beta_den_deg_Z(an, am), an, am))),
           rat_poly_general_den_deg_Z
             (am,
              rat_poly_sub_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (hyperbola_alpha_num_deg_Z(an, am),
                    hyperbola_alpha_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_den_deg_Z
                   (hyperbola_alpha_num_deg_Z(an, am),
                    hyperbola_alpha_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_num_deg_Z
                   (hyperbola_beta_num_deg_Z(an, am),
                    hyperbola_beta_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_den_deg_Z
                   (hyperbola_beta_num_deg_Z(an, am),
                    hyperbola_beta_den_deg_Z(an, am), an, am))),
           rat_poly_add_general_num_deg_Z
             (an, am,
              rat_poly_sub_general_num_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (hyperbola_alpha_num_deg_Z(an, am),
                    hyperbola_alpha_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_den_deg_Z
                   (hyperbola_alpha_num_deg_Z(an, am),
                    hyperbola_alpha_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_num_deg_Z
                   (hyperbola_beta_num_deg_Z(an, am),
                    hyperbola_beta_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_den_deg_Z
                   (hyperbola_beta_num_deg_Z(an, am),
                    hyperbola_beta_den_deg_Z(an, am), an, am)),
               rat_poly_sub_general_den_deg_Z
                (rat_poly_mul_general_num_deg_Z
                   (hyperbola_alpha_num_deg_Z(an, am),
                    hyperbola_alpha_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_den_deg_Z
                   (hyperbola_alpha_num_deg_Z(an, am),
                    hyperbola_alpha_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_num_deg_Z
                   (hyperbola_beta_num_deg_Z(an, am),
                    hyperbola_beta_den_deg_Z(an, am), an, am),
                 rat_poly_mul_general_den_deg_Z
                   (hyperbola_beta_num_deg_Z(an, am),
                    hyperbola_beta_den_deg_Z(an, am), an, am)))) *
        rat_poly_store_value_exists_Z(&(h->center.x), an, am, cx_num, cx_den)
  */
  rat_poly_mul_general(&(ws->op_real_x),
                       &(ws->real_x), &(ws->real_alpha), &(h->dir_x));
  rat_poly_mul_general(&(ws->op_imag_x),
                       &(ws->imag_x), &(ws->imag_beta), &(h->dir_y));
  rat_poly_sub_general(&(ws->op_x_shift),
                       &(ws->x_shift), &(ws->real_x), &(ws->imag_x));
  rat_poly_add_general(&(ws->op_out_x),
                       &(ws->out.x), &(h->center.x), &(ws->x_shift));

  /*@ Assert
        rat_poly_store_exists_Z(&(ws->real_alpha)) *
        rat_poly_store_exists_Z(&(h->dir_y)) *
        rat_poly_store_exists_Z(&(ws->real_y)) *
        rat_poly_store_exists_Z(&(ws->imag_beta)) *
        rat_poly_store_exists_Z(&(h->dir_x)) *
        rat_poly_store_exists_Z(&(ws->imag_y)) *
        rat_poly_store_exists_Z(&(ws->y_shift)) *
        rat_poly_store_exists_Z(&(h->center.y)) *
        rat_poly_store_exists_Z(&(ws->out.y))
  */
  poly_frac_mul(&(ws->real_y), &(ws->real_alpha), &(h->dir_y));
  poly_frac_mul(&(ws->imag_y), &(ws->imag_beta), &(h->dir_x));
  poly_frac_add(&(ws->y_shift), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->real_y), &(ws->imag_y));
  poly_frac_add(&(ws->out.y), ws->sub_tmp1, ws->sub_tmp2,
                &(h->center.y), &(ws->y_shift));
}

struct rat_point rat_hyperbola_param_pair(struct rat_hyperbola_param_workspace *ws,
                                          struct rat_hyperbola *h,
                                          struct rat_poly *t,
                                          struct rat_poly *one,
                                          struct rat_poly *two)
/*@
  Require ws != 0 && h != 0 && t != 0 && one != 0 && two != 0
  Ensure emp
*/
{
  rat_hyperbola_param_point_impl(ws, h, t, one, two);
  return ws->out;
}

struct rat_point rat_hyperbola_param_point(struct rat_hyperbola_param_workspace *ws,
                                           struct rat_hyperbola *h,
                                           struct rat_poly *t,
                                           struct rat_poly *one,
                                           struct rat_poly *two)
/*@
  Require ws != 0 && h != 0 && t != 0 && one != 0 && two != 0
  Ensure emp
*/
{
  rat_hyperbola_param_point_impl(ws, h, t, one, two);
  return ws->out;
}

struct rat_point rat_hyperbola_missed_point(struct rat_center_conic_missed_point_workspace *ws,
                                            struct rat_hyperbola *h,
                                            struct rat_poly *zero)
/*@
  Require ws != 0 && h != 0 && zero != 0 &&
          &(h->center.x) != 0 && &(h->center.y) != 0 &&
          &(h->real_scale) != 0 && &(h->dir_x) != 0 && &(h->dir_y) != 0 &&
          &(ws->real_x) != 0 && &(ws->real_y) != 0 &&
          &(ws->out.x) != 0 && &(ws->out.y) != 0
  Ensure emp
*/
{
  poly_frac_mul(&(ws->real_x), &(h->real_scale), &(h->dir_x));
  poly_frac_mul(&(ws->real_y), &(h->real_scale), &(h->dir_y));
  poly_frac_sub(&(ws->out.x), ws->sub_tmp1, ws->sub_tmp2,
                &(h->center.x), &(ws->real_x));
  poly_frac_sub(&(ws->out.y), ws->sub_tmp1, ws->sub_tmp2,
                &(h->center.y), &(ws->real_y));
  return ws->out;
}

struct rat_conic rat_conic_normalize(struct rat_conic_normalize_workspace *ws,
                                     struct rat_conic *raw)
{
  if (!rat_poly_is_zero(&(raw->A))) {
    poly_frac_div(&(ws->out.A), &(raw->A), &(raw->A));
    poly_frac_div(&(ws->out.B), &(raw->B), &(raw->A));
    poly_frac_div(&(ws->out.C), &(raw->C), &(raw->A));
    poly_frac_div(&(ws->out.D), &(raw->D), &(raw->A));
    poly_frac_div(&(ws->out.E), &(raw->E), &(raw->A));
    poly_frac_div(&(ws->out.F), &(raw->F), &(raw->A));
  } else if (!rat_poly_is_zero(&(raw->B))) {
    poly_frac_div(&(ws->out.A), &(raw->A), &(raw->B));
    poly_frac_div(&(ws->out.B), &(raw->B), &(raw->B));
    poly_frac_div(&(ws->out.C), &(raw->C), &(raw->B));
    poly_frac_div(&(ws->out.D), &(raw->D), &(raw->B));
    poly_frac_div(&(ws->out.E), &(raw->E), &(raw->B));
    poly_frac_div(&(ws->out.F), &(raw->F), &(raw->B));
  } else {
    poly_frac_div(&(ws->out.A), &(raw->A), &(raw->C));
    poly_frac_div(&(ws->out.B), &(raw->B), &(raw->C));
    poly_frac_div(&(ws->out.C), &(raw->C), &(raw->C));
    poly_frac_div(&(ws->out.D), &(raw->D), &(raw->C));
    poly_frac_div(&(ws->out.E), &(raw->E), &(raw->C));
    poly_frac_div(&(ws->out.F), &(raw->F), &(raw->C));
  }
  return ws->out;
}

struct rat_conic rat_hyperbola_conic_raw(struct rat_hyperbola_conic_workspace *ws,
                                         struct rat_hyperbola *h,
                                         struct rat_poly *zero,
                                         struct rat_poly *two)
/*@
  Require ws != 0 && h != 0 && zero != 0 && two != 0 &&
          &(h->center.x) != 0 && &(h->center.y) != 0 &&
          &(h->real_scale) != 0 && &(h->imag_scale) != 0 &&
          &(h->dir_x) != 0 && &(h->dir_y) != 0 &&
          &(ws->raw.A) != 0 && &(ws->raw.B) != 0 && &(ws->raw.C) != 0 &&
          &(ws->raw.D) != 0 && &(ws->raw.E) != 0 && &(ws->raw.F) != 0
  Ensure emp
*/
{
  /*
   * Let q=(x-cx,y-cy), r=real_scale, s=imag_scale,
   * dx=dir_x, dy=dir_y.
   *
   * L1 = dx*(x-cx) + dy*(y-cy)
   * L2 = dx*(y-cy) - dy*(x-cx)
   *
   * The raw equation is:
   *   s^2*L1^2 - r^2*L2^2 - r^2*s^2*(dx^2+dy^2)^2 = 0.
   */
  /* Precompute scales and direction norms. */
  /*@ Assert
        rat_hyperbola_conic_input_resources_Z(h, zero, two) *
        rat_hyperbola_conic_raw_pre_resources_Z(ws) &&
        &(h->center.x) != 0 &&
        &(h->center.y) != 0 &&
        &(h->real_scale) != 0 &&
        &(h->imag_scale) != 0 &&
        &(h->dir_x) != 0 &&
        &(h->dir_y) != 0 &&
        &(ws->raw_a_left) != 0 &&
        &(ws->raw_a_right) != 0 &&
        &(ws->raw_b_sum) != 0 &&
        &(ws->raw_b_base) != 0 &&
        &(ws->raw_c_left) != 0 &&
        &(ws->raw_c_right) != 0 &&
        &(ws->raw_d_left_seed) != 0 &&
        &(ws->raw_d_left_core) != 0 &&
        &(ws->raw_d_left) != 0 &&
        &(ws->raw_d_right_seed) != 0 &&
        &(ws->raw_d_right_core) != 0 &&
        &(ws->raw_d_right) != 0 &&
        &(ws->raw_e_left_seed) != 0 &&
        &(ws->raw_e_left_core) != 0 &&
        &(ws->raw_e_left) != 0 &&
        &(ws->raw_e_right_seed) != 0 &&
        &(ws->raw_e_right_core) != 0 &&
        &(ws->raw_e_right) != 0 &&
        &(ws->neg_center_dot2) != 0 &&
        &(ws->center_cross2) != 0 &&
        &(ws->raw_f_left1) != 0 &&
        &(ws->raw_f_left2) != 0 &&
        &(ws->raw_f_left) != 0 &&
        &(ws->raw_f_scale) != 0 &&
        &(ws->raw_f_tail) != 0
  */
  poly_frac_mul(&(ws->real2), &(h->real_scale), &(h->real_scale));
  poly_frac_mul(&(ws->imag2), &(h->imag_scale), &(h->imag_scale));
  poly_frac_mul(&(ws->dir_x2), &(h->dir_x), &(h->dir_x));
  poly_frac_mul(&(ws->dir_y2), &(h->dir_y), &(h->dir_y));
  poly_frac_mul(&(ws->dir_xy), &(h->dir_x), &(h->dir_y));
  poly_frac_add(&(ws->dir_norm), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->dir_x2), &(ws->dir_y2));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->dir_x2)) *
        rat_poly_store_exists_Z(&(ws->dir_y2)) *
        rat_poly_store_exists_Z(&(ws->dir_norm))
  */
  poly_frac_mul(&(ws->dir_norm2), &(ws->dir_norm), &(ws->dir_norm));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->dir_norm)) *
        rat_poly_store_exists_Z(&(ws->dir_norm2))
  */

  /* Center projections. */
  poly_frac_mul(&(ws->center_dot_x), &(h->dir_x), &(h->center.x));
  poly_frac_mul(&(ws->center_dot_y), &(h->dir_y), &(h->center.y));
  poly_frac_add(&(ws->center_dot), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->center_dot_x), &(ws->center_dot_y));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->center_dot_x)) *
        rat_poly_store_exists_Z(&(ws->center_dot_y)) *
        rat_poly_store_exists_Z(&(ws->center_dot))
  */
  poly_frac_sub(&(ws->neg_center_dot), ws->sub_tmp1, ws->sub_tmp2,
                zero, &(ws->center_dot));
  /*@ Assert
        rat_poly_store_exists_Z(zero) *
        rat_poly_store_exists_Z(&(ws->center_dot)) *
        rat_poly_store_exists_Z(&(ws->neg_center_dot))
  */

  /* Center cross term. */
  poly_frac_mul(&(ws->center_cross_x), &(h->dir_y), &(h->center.x));
  poly_frac_mul(&(ws->center_cross_y), &(h->dir_x), &(h->center.y));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->center_cross_x)) *
        rat_poly_store_exists_Z(&(ws->center_cross_y))
  */
  poly_frac_sub(&(ws->center_cross), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->center_cross_x), &(ws->center_cross_y));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->center_cross_x)) *
        rat_poly_store_exists_Z(&(ws->center_cross_y)) *
        rat_poly_store_exists_Z(&(ws->center_cross))
  */

  /* raw.A = s^2*dx^2 - r^2*dy^2. */
  poly_frac_mul(&(ws->raw_a_left), &(ws->imag2), &(ws->dir_x2));
  poly_frac_mul(&(ws->raw_a_right), &(ws->real2), &(ws->dir_y2));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw_a_left)) *
        rat_poly_store_exists_Z(&(ws->raw_a_right))
  */
  poly_frac_sub(&(ws->raw.A), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->raw_a_left), &(ws->raw_a_right));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw.A))
  */

  /* raw.B = 2*(s^2+r^2)*dx*dy. */
  poly_frac_add(&(ws->raw_b_sum), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->imag2), &(ws->real2));
  poly_frac_mul(&(ws->raw_b_base), &(ws->raw_b_sum), &(ws->dir_xy));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw_b_sum)) *
        rat_poly_store_exists_Z(&(ws->raw_b_base))
  */
  poly_frac_mul(&(ws->raw.B), two, &(ws->raw_b_base));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw.B))
  */

  /* raw.C = s^2*dy^2 - r^2*dx^2. */
  poly_frac_mul(&(ws->raw_c_left), &(ws->imag2), &(ws->dir_y2));
  poly_frac_mul(&(ws->raw_c_right), &(ws->real2), &(ws->dir_x2));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw_c_left)) *
        rat_poly_store_exists_Z(&(ws->raw_c_right))
  */
  poly_frac_sub(&(ws->raw.C), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->raw_c_left), &(ws->raw_c_right));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw.C))
  */

  /*
   * raw.D = 2*s^2*dx*(-center_dot) + 2*r^2*dy*center_cross.
   */
  poly_frac_mul(&(ws->raw_d_left_seed), &(ws->imag2), &(h->dir_x));
  poly_frac_mul(&(ws->raw_d_left_core),
                &(ws->raw_d_left_seed), &(ws->neg_center_dot));
  poly_frac_mul(&(ws->raw_d_left), two, &(ws->raw_d_left_core));
  poly_frac_mul(&(ws->raw_d_right_seed), &(ws->real2), &(h->dir_y));
  poly_frac_mul(&(ws->raw_d_right_core),
                &(ws->raw_d_right_seed), &(ws->center_cross));
  poly_frac_mul(&(ws->raw_d_right), two, &(ws->raw_d_right_core));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw_d_left)) *
        rat_poly_store_exists_Z(&(ws->raw_d_right))
  */
  poly_frac_add(&(ws->raw.D), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->raw_d_left), &(ws->raw_d_right));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw.D))
  */

  /*
   * raw.E = 2*s^2*dy*(-center_dot) - 2*r^2*dx*center_cross.
   */
  poly_frac_mul(&(ws->raw_e_left_seed), &(ws->imag2), &(h->dir_y));
  poly_frac_mul(&(ws->raw_e_left_core),
                &(ws->raw_e_left_seed), &(ws->neg_center_dot));
  poly_frac_mul(&(ws->raw_e_left), two, &(ws->raw_e_left_core));
  poly_frac_mul(&(ws->raw_e_right_seed), &(ws->real2), &(h->dir_x));
  poly_frac_mul(&(ws->raw_e_right_core),
                &(ws->raw_e_right_seed), &(ws->center_cross));
  poly_frac_mul(&(ws->raw_e_right), two, &(ws->raw_e_right_core));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw_e_left)) *
        rat_poly_store_exists_Z(&(ws->raw_e_right))
  */
  poly_frac_sub(&(ws->raw.E), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->raw_e_left), &(ws->raw_e_right));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw.E))
  */

  /*
   * raw.F = s^2*(-center_dot)^2
   *       - r^2*center_cross^2
   *       - r^2*s^2*(dx^2+dy^2)^2.
   */
  poly_frac_mul(&(ws->neg_center_dot2),
                &(ws->neg_center_dot), &(ws->neg_center_dot));
  poly_frac_mul(&(ws->center_cross2),
                &(ws->center_cross), &(ws->center_cross));
  poly_frac_mul(&(ws->raw_f_left1), &(ws->imag2), &(ws->neg_center_dot2));
  poly_frac_mul(&(ws->raw_f_left2), &(ws->real2), &(ws->center_cross2));
  poly_frac_sub(&(ws->raw_f_left), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->raw_f_left1), &(ws->raw_f_left2));
  poly_frac_mul(&(ws->raw_f_scale), &(ws->real2), &(ws->imag2));
  poly_frac_mul(&(ws->raw_f_tail), &(ws->raw_f_scale), &(ws->dir_norm2));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw_f_left)) *
        rat_poly_store_exists_Z(&(ws->raw_f_tail))
  */
  poly_frac_sub(&(ws->raw.F), ws->sub_tmp1, ws->sub_tmp2,
                &(ws->raw_f_left), &(ws->raw_f_tail));
  /*@ Assert
        rat_poly_store_exists_Z(&(ws->raw.A)) *
        rat_poly_store_exists_Z(&(ws->raw.B)) *
        rat_poly_store_exists_Z(&(ws->raw.C)) *
        rat_poly_store_exists_Z(&(ws->raw.D)) *
        rat_poly_store_exists_Z(&(ws->raw.E)) *
        rat_poly_store_exists_Z(&(ws->raw.F))
  */

  return ws->raw;
}

struct rat_conic rat_hyperbola_conic_coeffs(struct rat_hyperbola_conic_workspace *ws,
                                            struct rat_hyperbola *h,
                                            struct rat_poly *zero,
                                            struct rat_poly *two)
/*@
  Require ws != 0 && h != 0 && zero != 0 && two != 0
  Ensure emp
*/
{
  rat_hyperbola_conic_raw(ws, h, zero, two);
  return rat_conic_normalize(&(ws->normalize_ws), &(ws->raw));
}
