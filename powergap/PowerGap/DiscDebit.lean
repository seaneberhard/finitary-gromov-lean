/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscCharge

/-! Moment-dependent tolerances make the simultaneous cost summable. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def tol : ℝ := 1/100000000

def debit (h N : ℕ) (ε : ℝ) := Rate h N (2*ε) / tol^2

theorem tol_pos : 0 < tol := by norm_num [tol]
theorem debit_nonneg (h N : ℕ) (ε : ℝ) : 0 ≤ debit h N ε := by
  unfold debit Rate
  positivity

theorem realPoly_sub (N : ℕ) (f g : ℕ → ℝ) (z : ℂ) :
    realPoly N (fun i => f i-g i) z = realPoly N f z - realPoly N g z := by
  simp only [realPoly,poly,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem weighted (l : N ≤ 2^h) {f g : ℕ → ℝ} (b : ∀ i < N, |f i-g i| ≤ 2*ε) (m : ℕ) :
    Charge N (debit h N ε*(1/2)^m)
      (fun z => ‖realPoly N f z-realPoly N g z‖ ≤ tol*2^m) := by
  obtain ⟨A,c,u⟩ := radial_exists (f := fun i => f i-g i) l b
  have p := tol_pos
  refine ⟨fun k => A k/tol^2*(1/2)^m,?_,?_⟩
  · rw [← sum_mul,← sum_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right c (by positivity)) (by positivity)
  intro k hk
  obtain ⟨d,q⟩ := u k hk
  refine ⟨by positivity,fun w z v => ?_⟩
  dsimp only at w
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity)] at w
  rw [← realPoly_sub]
  apply le_of_sq_le_sq _ (by positivity)
  refine (q z v).trans (w.trans ?_)
  rw [mul_pow,mul_comm (tol^2)]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) (sq_nonneg _)

theorem unweighted (l : N ≤ 2^h) {f g : ℕ → ℝ} (b : ∀ i < N, |f i-g i| ≤ 2*ε) :
    Charge N (debit h N ε) (fun z => ‖realPoly N f z-realPoly N g z‖ ≤ tol) := by
  simpa only [pow_zero,mul_one] using weighted l b 0

end Disc

end Sketch
end BGT.Gap.Power.Rotations
