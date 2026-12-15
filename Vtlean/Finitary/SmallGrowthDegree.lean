import Vtlean.Finitary.NonexhaustionGrowth

/-! # The degree supplied by the actual small-ball volume -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

noncomputable def ballGrowthDegree (S : Finset G) (r : ℝ) : ℝ :=
  Real.log ((wordBall S ⌊r⌋₊).card : ℝ) / Real.log r

/-- The logarithmic degree gives an exact polynomial expression for the volume. -/
theorem wordBall_card_eq_rpow_degree (S : Finset G) {r : ℝ} (hr : 1 < r) :
    ((wordBall S ⌊r⌋₊).card : ℝ) = r ^ ballGrowthDegree S r := by
  have hcard : (0 : ℝ) < (wordBall S ⌊r⌋₊).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, wordBall_one_mem S _⟩
  have hlog : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  rw [ballGrowthDegree, Real.rpow_def_of_pos (by linarith : 0 < r)]
  have heq : Real.log r * (Real.log ((wordBall S ⌊r⌋₊).card : ℝ) / Real.log r) =
      Real.log ((wordBall S ⌊r⌋₊).card : ℝ) := by field_simp
  rw [heq, Real.exp_log hcard]

end Vtlean.Finitary
