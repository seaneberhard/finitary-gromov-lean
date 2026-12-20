/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalPrior
public import PowerGap.DivisorScale

/-! Carry the packing hypothesis at strictly smaller initial parameters through dimension descent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

def PackingPrior (t d : ℕ) :=
  ∃ Q T, divisorBase ≤ Q ∧ Q ≤ T ∧ T ≤ t ∧ d*Q^3000001 ≤ T^3000001 ∧ ShorterPacking Q T

theorem PackingPrior.restrict {t d m : ℕ} (p : PackingPrior t d) (u : m ≤ d) : PackingPrior t m := by
  obtain ⟨Q,T,a,b,c,f,h⟩ := p
  exact ⟨Q,T,a,b,c,(Nat.mul_le_mul_right _ u).trans f,h⟩

theorem divisorBase_log : 2^primeCutoff ≤ divisorBase := by
  rw [divisorBase_eq]
  exact Nat.le_add_left _ _

theorem primeCutoff_large : 2^64 ≤ primeCutoff := by
  rw [primeCutoff_eq]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem divisorBase_three : 6000003 ≤ divisorBase :=
  (by decide : 6000003 ≤ (2:ℕ)^24).trans ((Nat.pow_le_pow_right (by decide)
    ((by decide : 24 ≤ (2:ℕ)^64).trans primeCutoff_large)).trans divisorBase_log)

end Sketch
end BGT.Gap.Power.Rotations
