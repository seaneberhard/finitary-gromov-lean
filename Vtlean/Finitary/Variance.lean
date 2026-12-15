import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite variance and range extraction

This is the final, purely finite step of the manuscript's large-range argument.
An arbitrary orthonormal basis suffices: no largest eigenvector needs to be constructed.
The martingale estimate that supplies the total coordinate variance is a separate input.
-/

namespace Vtlean.Finitary

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

noncomputable def finiteMean (p f : Ω → ℝ) : ℝ := ∑ x, p x * f x

noncomputable def finiteVariance (p f : Ω → ℝ) : ℝ :=
  ∑ x, p x * (f x - finiteMean p f) ^ 2

private theorem secondMoment_expand (p f : Ω → ℝ) (hp : ∑ x, p x = 1) (c : ℝ) :
    ∑ x, p x * (f x - c) ^ 2 = ∑ x, p x * f x ^ 2 - 2 * c * finiteMean p f + c ^ 2 := by
  have heq : ∀ x, p x * (f x - c) ^ 2 =
      p x * f x ^ 2 - (2 * c) * (p x * f x) + c ^ 2 * p x := by
    intro x; ring
  simp_rw [heq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hp, mul_one]
  rfl

/-- Centering at the mean minimizes the weighted second moment. -/
theorem finiteVariance_add_sq (p f : Ω → ℝ) (hp : ∑ x, p x = 1) (c : ℝ) :
    finiteVariance p f + (finiteMean p f - c) ^ 2 = ∑ x, p x * (f x - c) ^ 2 := by
  rw [finiteVariance, secondMoment_expand p f hp, secondMoment_expand p f hp]
  ring

theorem finiteVariance_le_secondMoment (p f : Ω → ℝ) (hp : ∑ x, p x = 1) (c : ℝ) :
    finiteVariance p f ≤ ∑ x, p x * (f x - c) ^ 2 := by
  rw [← finiteVariance_add_sq p f hp c]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Weighted pigeonhole also returns a point of positive mass. -/
theorem exists_ge_of_weighted_average (p f : Ω → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {a : ℝ}
    (havg : a ≤ ∑ x, p x * f x) :
    ∃ x, 0 < p x ∧ a ≤ f x := by
  have hpos : ∃ x, 0 < p x := by
    by_contra! h
    have hz : ∑ x, p x ≤ 0 := Finset.sum_nonpos (fun x _ => h x)
    linarith
  obtain ⟨x₀, hx₀⟩ := hpos
  by_contra! hbad
  have hlt : ∑ x, p x * f x < ∑ x, p x * a := by
    apply Finset.sum_lt_sum
    · intro x _
      rcases eq_or_lt_of_le (hp0 x) with hx | hx
      · simp [← hx]
      · exact (mul_lt_mul_of_pos_left (hbad x hx) hx).le
    · exact ⟨x₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hbad x₀ hx₀) hx₀⟩
  rw [← Finset.sum_mul, hp1, one_mul] at hlt
  linarith

/-- A lower bound on total coordinate variance yields a coordinate and a point with
large displacement from any specified center. This avoids spectral diagonalization
of the covariance operator in the large-range proposition. -/
theorem exists_large_coordinate [Nonempty ι] (p : Ω → ℝ) (f : ι → Ω → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (center : ι → ℝ) {a : ℝ}
    (hvariance : (Fintype.card ι : ℝ) * a ≤ ∑ i, finiteVariance p (f i)) :
    ∃ i x, 0 < p x ∧ a ≤ (f i x - center i) ^ 2 := by
  have hex : ∃ i, a ≤ finiteVariance p (f i) := by
    by_contra! hbad
    have hlt : ∑ i, finiteVariance p (f i) < ∑ _i : ι, a :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hbad i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨i, hi⟩ := hex
  obtain ⟨x, hx, hlarge⟩ := exists_ge_of_weighted_average p
    (fun x => (f i x - center i) ^ 2) hp0 hp1
      (hi.trans (finiteVariance_le_secondMoment p (f i) hp1 (center i)))
  exact ⟨i, x, hx, hlarge⟩

end Vtlean.Finitary
