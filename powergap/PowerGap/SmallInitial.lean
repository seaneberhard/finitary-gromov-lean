/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.InitialRescale
public import PowerGap.PaceOrbitExclusion
public import PowerGap.TightRound
public import PowerGap.LocalHypothesis

/-! An independent shorter packing theorem covers all small starting dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {u e d i r b B v x y : ℕ}

theorem pilot_compare (up : 0 < u) (top : v^300001 ≤ u^(r+1))
    (line : (r+1)*x ≤ 300001*y) : v^x ≤ u^y := by
  by_contra! h
  have z := Nat.pow_lt_pow_left h (by decide : (300001:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm x,mul_comm y,pow_mul v] at z
  exact z.not_ge ((Nat.pow_le_pow_left top x).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right up line)))

variable {t : ℕ}
theorem pilot_fine (up : 0 < u) (xf : u^r ≤ v^300001)
    (line : x*300001 ≤ r*y) : u^x ≤ v^y := by
  apply (Nat.pow_le_pow_iff_left (by decide : (300001:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm y,pow_mul v]
  exact (Nat.pow_le_pow_right up line).trans
    ((pow_mul u r y).le.trans (Nat.pow_le_pow_left xf y))

theorem initial_cover (base : divisorBase ≤ t) (big : 6000001 ≤ t)
    (lower : t ≤ u) (m : ℕ) (dim : m ≤ t^3000000) (_mp : 0 < m) (low : m ≤ u^2690000) :
    CoveredProducts (2^(t^1512398)) m (2^(u^4512400)) (u^4512404) := by
  have ha : 24 ≤ Pace.Sketch.primeCutoff := by
    rw [Pace.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 14*Pace.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Pace.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (14:ℕ) ≤ 2^4)).trans ?_
    rw [← pow_add]
  have start : 2*5030004+1 ≤ Pace.Sketch.divisorBase ∧ Pace.Sketch.divisorBase^7 ≤ divisorBase := by
    rw [Pace.Sketch.divisorBase_eq,divisorBase_eq]
    exact cutoff_power ha hb
  apply initial_rescale start.1 (start.2.trans base) big lower dim low
  intro v h x hx
  exact Pace.Sketch.uniform_packing h hx le_rfl

end Sketch
end BGT.Gap.Power.Rotations
