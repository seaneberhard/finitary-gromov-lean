import Vtlean.Finitary.BinaryWordRealGrowth
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Affine contraction ping-pong in a normed real vector space -/

namespace Vtlean.Finitary

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common linear contraction and a nonzero translation give disjoint images
of the norm ball of radius twice the translation norm. Complex expanding eigenspaces can use the same
criterion after restriction of scalars; no real-eigenvalue hypothesis is used. -/
theorem binaryWordsInjective_of_affine_contraction_nonzero [MulAction G E]
    {a b : G} (T : E →L[ℝ] E) {v : E} (hT : ‖T‖ < 1 / 4) (hv : v ≠ 0)
    (ha : ∀ x : E, a • x = T x) (hb : ∀ x : E, b • x = T x + v) :
    BinaryWordsInjective a b := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsmall : ∀ x : E, ‖x‖ ≤ 2 * ‖v‖ → ‖T x‖ < ‖v‖ / 2 := by
    intro x hx
    have hbound := (T.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg T))
    nlinarith [mul_pos (sub_pos.mpr hT) hvpos]
  apply binaryWordsInjective_of_pingPong (D := {x : E | ‖x‖ ≤ 2 * ‖v‖})
  · exact ⟨0, by simp⟩
  · intro x hx
    rw [ha]
    change ‖T x‖ ≤ 2 * ‖v‖
    linarith [hsmall x hx]
  · intro x hx
    rw [hb]
    change ‖T x + v‖ ≤ 2 * ‖v‖
    have hbound := norm_add_le (T x) v
    linarith [hsmall x hx]
  · intro x hx y hy heq
    rw [ha, hb] at heq
    have heqv : v = T x - T y := eq_sub_of_add_eq (by simpa [add_comm] using heq.symm)
    have hbound := norm_sub_le (T x) (T y)
    rw [← heqv] at hbound
    linarith [hsmall x hx, hsmall y hy]

/-- Unit translations are a special case of the nonzero-translation criterion. -/
theorem binaryWordsInjective_of_affine_contraction [MulAction G E]
    {a b : G} (T : E →L[ℝ] E) {v : E} (hT : ‖T‖ < 1 / 4) (hv : ‖v‖ = 1)
    (ha : ∀ x : E, a • x = T x) (hb : ∀ x : E, b • x = T x + v) :
    BinaryWordsInjective a b :=
  binaryWordsInjective_of_affine_contraction_nonzero T hT
    (norm_ne_zero_iff.mp (by rw [hv]; norm_num)) ha hb

/-- A strict linear contraction and a nonzero translation internally supply
a suitable common power and a freely distinguishable pair. -/
theorem exists_binaryWordsInjective_of_contraction_translation [MulAction G E]
    {a t : G} (T : E →L[ℝ] E) {v : E} (hT : ‖T‖ < 1) (hv : v ≠ 0)
    (ha : ∀ x : E, a • x = T x) (ht : ∀ x : E, t • x = x + v) :
    ∃ n : ℕ, BinaryWordsInjective (a ^ n) (t * a ^ n) := by
  have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hT
  have hpow : ∀ k : ℕ, ∀ x : E, a ^ k • x = (T ^ k) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        rw [pow_succ', mul_smul, ih, ha, pow_succ']
        rfl
  refine ⟨n, binaryWordsInjective_of_affine_contraction_nonzero (T ^ n)
    ((norm_pow_le T n).trans_lt hn) hv (hpow n) ?_⟩
  intro x
  rw [mul_smul, hpow, ht]

/-- Arbitrarily weak strict contractions suffice for actual exponential growth:
the power, binary pair, and word budgets are selected inside the proof. -/
theorem exists_exponential_manuscript_growth_of_contraction_translation
    [DecidableEq G] [MulAction G E] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    {a t : G} (T : E →L[ℝ] E) {v : E} (hT : ‖T‖ < 1) (hv : v ≠ 0)
    (ha : ∀ x : E, a • x = T x) (ht : ∀ x : E, t • x = x + v) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  obtain ⟨n, hn⟩ := exists_binaryWordsInjective_of_contraction_translation T hT hv ha ht
  exact exists_exponential_manuscript_growth_of_binaryWords S hgen hn

/-- The affine contraction criterion gives an actual exponential lower bound
in the exact word metric of any finite whole-group generating set. -/
theorem exists_exponential_manuscript_growth_of_affine_contraction
    [DecidableEq G] [MulAction G E] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    {a b : G} (T : E →L[ℝ] E) {v : E} (hT : ‖T‖ < 1 / 4) (hv : ‖v‖ = 1)
    (ha : ∀ x : E, a • x = T x) (hb : ∀ x : E, b • x = T x + v) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) :=
  exists_exponential_manuscript_growth_of_binaryWords S hgen
    (binaryWordsInjective_of_affine_contraction T hT hv ha hb)

end Vtlean.Finitary
