/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldMeans

/-! One pair of subproducts differing by insertion of the test letter.
Two successive averages are almost invariant under this letter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Real ContinuousLinearMap InnerProductSpace Sketch
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X U V Z : Rot E} {p q k m : ℕ} {a b δ ε : ℝ} {A B D : E →L[ℝ] E} {x : E}

theorem move_post (h : ‖op X * A - A‖ ≤ a) (u : ‖B‖ ≤ 1) :
    ‖op X * (A*B) - A*B‖ ≤ a := by
  rw [← mul_assoc, ← sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) u).trans h)

theorem move_pre (h : ‖op X * A - A‖ ≤ a) (u : ‖A‖ ≤ 1)
    (v : ‖B‖ ≤ 1) (c : commError B X ≤ b) :
    ‖op X * (B*A) - B*A‖ ≤ b+a := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (B * (op X * A)) _).trans
  rw [← mul_assoc,← mul_assoc B, ← sub_mul, mul_assoc B, ← mul_sub]
  have c' : ‖op X * B - B * op X‖ ≤ b := (norm_sub_rev _ _).trans_le c
  refine add_le_add ?_ ?_
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) u).trans c')
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) v).trans h)

theorem move_pair (x : ‖A‖ ≤ 1) (u : ‖op U * A - A‖ ≤ a)
    (v : ‖op V * A - A‖ ≤ b) (e : ud (X*U) V ≤ ε) :
    ‖op X * A - A‖ ≤ a + (ε + b) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (op (X*U) * A) _).trans
  refine add_le_add ?_ ((norm_sub_le_norm_sub_add_norm_sub _ (op V * A) _).trans (add_le_add ?_ v))
  · rw [map_mul, mul_assoc, ← mul_sub, op_left, norm_sub_rev]
    exact u
  · rw [← sub_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) x).trans e)

theorem ce_pair (h : ce X U ≤ ε) (e : ud (X*U) V ≤ ε) :
    ce V U ≤ 3*ε := by
  unfold ce
  apply (ud.tri _ (X*U*U) _).trans
  apply le_trans (b := ε + (ε + ε)) _ (le_of_eq (by ring))
  rw [ud.right,ud.symm V (X*U)]
  refine add_le_add e ((ud.tri _ (U*(X*U)) _).trans (add_le_add ?_ ?_))
  · rw [← mul_assoc U X U,ud.right]
    exact h
  · rw [ud.left]
    exact e

def diff (p : ℕ) (X : Rot E) : E →L[ℝ] E := 1 - avg p X

theorem diff_apply (p : ℕ) (X : Rot E) (x : E) : diff p X x = x - avg p X x := rfl

theorem diff_bound (pp : 0 < p) (X : Rot E) (x : E) : ‖diff p X x‖ ≤ 2*‖x‖ := by
  rw [diff_apply,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (maps_unit (avg_norm pp X) x))

theorem diff_near (pp : 0 < p) (h : ‖op X * A - A‖ ≤ δ) (x : E) :
    ‖diff p X (A x)‖ ≤ p*δ*‖x‖ := by
  rw [diff_apply, norm_sub_rev, mul_assoc]
  apply avg_move pp
  exact (le_opNorm (op X*A-A) x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem diff_comm (pp : 0 < p) (h : commError A X ≤ δ) (x : E) :
    ‖diff p X (A x) - A (diff p X x)‖ ≤ p*δ*‖x‖ := by
  have e : diff p X (A x) - A (diff p X x) = (A*avg p X - avg p X*A) x := by
    rw [diff_apply, diff_apply, map_sub, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    abel
  rw [e]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (avg_comm pp h) (norm_nonneg _))

variable [FiniteDimensional ℝ E]

theorem smooth_pair (qq : 0 < q) (h : ce X U ≤ ε) (e : ud (X*U) V ≤ ε) :
    ‖op X * (smooth q V * smooth q U) - smooth q V * smooth q U‖ ≤
    7*q*ε + 4/(q:ℝ) := by
  have ep := (ce.nonneg _ _).trans h
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast qq
  have u := move_pre (smooth_fixed qq U) (smooth_norm qq U) (smooth_norm qq V)
    (smooth_comm qq (ce_pair h e))
  have v := move_post (smooth_fixed qq V) (smooth_norm qq U)
  apply (move_pair (maps_mul (smooth_norm qq V) (smooth_norm qq U)) u v e).trans
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right q1 ep]

theorem smooth_swap (pp : 0 < p) (qq : 0 < q) (h : ce X U ≤ ε) (x : E) :
    ‖diff p X (smooth q U x) - smooth q U (diff p X x)‖ ≤
      2*p*q*ε*‖x‖ := by
  rw [ce.symm] at h
  exact (diff_comm pp (smooth_comm qq h) x).trans_eq (by ring)

theorem smooth_twice (pp : 0 < p) (qq : 0 < q)
    (h : ce X U ≤ ε) (g : ce X V ≤ ε) (e : ud (X*U) V ≤ ε) (x : E) :
    ‖smooth q V (smooth q U (diff p X x))‖ ≤
      (11*p*q*ε + 4*p/(q:ℝ))*‖x‖ := by
  let R := smooth q U
  let S := smooth q V
  let D := diff p X
  have ep := (ce.nonneg _ _).trans h
  have u : ‖S (R (D x)) - S (D (R x))‖ ≤ 2*p*q*ε*‖x‖ := by
    rw [norm_sub_rev, ← map_sub]
    exact (maps_unit (smooth_norm qq V) _).trans (smooth_swap pp qq h x)
  have v : ‖S (D (R x)) - D (S (R x))‖ ≤ 2*p*q*ε*‖x‖ := by
    rw [norm_sub_rev]
    exact (smooth_swap pp qq g (R x)).trans
      (mul_le_mul_of_nonneg_left (maps_unit (smooth_norm qq U) _) (by positivity))
  have f : ‖D (S (R x))‖ ≤ p*(7*q*ε + 4/(q:ℝ))*‖x‖ :=
    diff_near pp (smooth_pair qq h e) x
  have z := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add u v)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add z f).trans_eq (by ring))

end BGT.Gap.Power.Rotations.ShortProbes
