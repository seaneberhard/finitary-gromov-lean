/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapPrior
public import PowerGap.CapPacking
public import PowerGap.FrontCutoff
public import PowerGap.RampGrid

/-! One explicit entry scale works for both rounds of covering. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

def coverStart (u r k L : ℕ) :=
  max (max 2000000000 u) (max r (max divisorBase (max (2^k) (2^L))))

theorem coverStart_large (u r k L : ℕ) : 2000000000 ≤ coverStart u r k L :=
  (le_max_left _ _).trans (le_max_left _ _)

variable {u r k L t : ℕ}

theorem prior_ready (old : Earlier u) (cp : Prior r 1506598 4506600)
    (p : 10^160 ≤ L) (huge : 2^100000 ≤ k) :
    Prior ((coverStart u r k L)^22) 1285715 4285740 := by
  apply covered_to_prior (coverStart_large _ _ _ _)
  intro t h y ty
  obtain ⟨l,v⟩ := max_le_iff.mp h
  obtain ⟨big,a⟩ := max_le_iff.mp l
  obtain ⟨b,h⟩ := max_le_iff.mp v
  obtain ⟨base,h⟩ := max_le_iff.mp h
  obtain ⟨limit,z⟩ := max_le_iff.mp h
  obtain ⟨x,xp⟩ := Budget.make_scale big limit huge
  intro E _ _ _ _ G C
  exact cover_packing old cp (probe_explicit p z) xp ty base a b G C

theorem prior_scale (p : 10^160 ≤ L) (huge : 2^100000 ≤ k)
    (h : (coverStart u r k L)^22 ≤ t) :
    2000000000 ≤ t ∧ u ≤ t ∧ divisorBase ≤ t ∧ ProbeSpace t ∧ ∃ x, Relay.Scale t x := by
  have e := (Nat.le_self_pow (by decide : (22:ℕ) ≠ 0) _).trans h
  obtain ⟨a,b⟩ := max_le_iff.mp e
  obtain ⟨big,le⟩ := max_le_iff.mp a
  obtain ⟨_,b⟩ := max_le_iff.mp b
  obtain ⟨base,b⟩ := max_le_iff.mp b
  obtain ⟨limit,z⟩ := max_le_iff.mp b
  exact ⟨big,le,base,probe_explicit p z,Relay.make_scale big limit huge⟩

end Front
end BGT.Gap.Power.Rotations
