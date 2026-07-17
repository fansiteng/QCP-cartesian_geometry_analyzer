/* This suite uses deg as the active coefficient-array length. */
struct rat_poly {
  int *num;
  int num_deg;
  int *den;
  int den_deg;
};

struct rat_poly_binary_workspace {
  struct rat_poly lhs;
  struct rat_poly rhs;
  int *sub_tmp1;
  int *sub_tmp2;
};

void poly_frac_add(struct rat_poly *out, int *tmp1, int *tmp2,
                   struct rat_poly *a, struct rat_poly *b);
void poly_frac_sub(struct rat_poly *out, int *tmp1, int *tmp2,
                   struct rat_poly *a, struct rat_poly *b);
void poly_frac_mul(struct rat_poly *out, struct rat_poly *a, struct rat_poly *b);
void poly_frac_div(struct rat_poly *out, struct rat_poly *a, struct rat_poly *b);
int poly_is_zero(int *a, int n);
int rat_poly_is_zero(struct rat_poly *p);
int rat_poly_equal(struct rat_poly *tmp, int *sub_tmp1, int *sub_tmp2,
                   struct rat_poly *a, struct rat_poly *b);
