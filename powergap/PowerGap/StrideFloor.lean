/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.RiseEntry
public import PowerGap.RisePrior
public import PowerGap.StrideGrid

/-! Use the previous cover on each smaller component. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {u r k L t : ℕ}

theorem refined_ready (old : Earlier u) (cp : Prior r 1506598 4506600)
    (p : 10^160 ≤ L) (huge : 2^100000 ≤ k) :
    Prior ((((coverStart u r k L)^22)^23)^23) 1195220 4195244 := by
  apply extended_prior (((coverStart_large u r k L).trans (Nat.le_self_pow (by decide : (22:ℕ) ≠ 0) _)).trans (Nat.le_self_pow (by decide : (23:ℕ) ≠ 0) _))
  intro t h y ty
  obtain ⟨big,a,base,g,x,xp⟩ := extended_scale p huge ((Nat.le_self_pow (by decide : (23:ℕ) ≠ 0) _).trans h)
  intro E _ _ _ _ G C
  exact extended_packing old (extended_ready old cp p huge) g xp ty base a h G C

theorem refined_scale (p : 10^160 ≤ L) (huge : 2^100000 ≤ k)
    (h : (coverStart u r k L)^22 ≤ t) :
    2000000000 ≤ t ∧ u ≤ t ∧ divisorBase ≤ t ∧ ProbeSpace t ∧ ∃ x, Runway.Scale t x := by
  have e := (Nat.le_self_pow (by decide : (22:ℕ) ≠ 0) _).trans h
  obtain ⟨a,b⟩ := max_le_iff.mp e
  obtain ⟨big,le⟩ := max_le_iff.mp a
  obtain ⟨_,b⟩ := max_le_iff.mp b
  obtain ⟨base,b⟩ := max_le_iff.mp b
  obtain ⟨limit,z⟩ := max_le_iff.mp b
  exact ⟨big,le,base,probe_explicit p z,Runway.make_scale big limit huge⟩

end Front
end BGT.Gap.Power.Rotations
