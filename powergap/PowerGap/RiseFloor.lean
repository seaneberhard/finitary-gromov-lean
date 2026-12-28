/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.RampEntry
public import PowerGap.RampPrior
public import PowerGap.RiseGrid

/-! Use the previous cover on each smaller component. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {u r k L t : ℕ}

theorem extended_ready (old : Earlier u) (cp : Prior r 1506598 4506600)
    (p : 10^160 ≤ L) (huge : 2^100000 ≤ k) :
    Prior (((coverStart u r k L)^22)^23) 1227273 4227298 := by
  apply larger_prior ((coverStart_large u r k L).trans (Nat.le_self_pow (by decide) _))
  intro t h y ty
  obtain ⟨big,a,base,g,x,xp⟩ := prior_scale p huge h
  intro E _ _ _ _ G C
  exact larger_packing old (prior_ready old cp p huge) g xp ty base a h G C

theorem extended_scale (p : 10^160 ≤ L) (huge : 2^100000 ≤ k)
    (h : (coverStart u r k L)^22 ≤ t) :
    2000000000 ≤ t ∧ u ≤ t ∧ divisorBase ≤ t ∧ ProbeSpace t ∧ ∃ x, Summit.Scale t x := by
  have e := (Nat.le_self_pow (by decide : (22:ℕ) ≠ 0) _).trans h
  obtain ⟨a,b⟩ := max_le_iff.mp e
  obtain ⟨big,le⟩ := max_le_iff.mp a
  obtain ⟨_,b⟩ := max_le_iff.mp b
  obtain ⟨base,b⟩ := max_le_iff.mp b
  obtain ⟨limit,z⟩ := max_le_iff.mp b
  exact ⟨big,le,base,probe_explicit p z,Summit.make_scale big limit huge⟩

end Front
end BGT.Gap.Power.Rotations
