/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkExcess

/-! The same cost estimates also bound the mass above the cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Bulk
open Finset
open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem arc_budget {L : ℕ} {B : ℝ}
    (np : 0 < N) (lp : 0 < L)
    (cost : 45*(N:ℝ)/L * (2*h+2) * B ≤ (N:ℝ)/5000)
    (wide : 10000*(45*(N:ℝ)/L) ≤ (2:ℝ)^h) :
    N*(1/2:ℝ)^h + (2*h+2)*B ≤ (L:ℝ) := by
  have p : 0 < (N:ℝ) := by positivity
  have j : 0 < (L:ℝ) := by positivity
  have a : (N:ℝ)*(1/2:ℝ)^h ≤ (L:ℝ)/2 := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    rw [← mul_div_assoc] at wide
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^h)).mpr
    linarith only [p,(div_le_iff₀ j).mp wide]
  have b : (2*(h:ℝ)+2)*B ≤ (L:ℝ)/2 := by
    apply le_of_mul_le_mul_left _ p
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at cost
    linarith only [mul_pos p j,(div_le_iff₀ j).mp cost]
  linarith only [a,b]

end BGT.Gap.Power.Rotations.Sketch.Bulk
