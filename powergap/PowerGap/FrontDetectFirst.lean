/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FrontReturnFlat
public import PowerGap.ScreenCard

/-! The first short resonance, with a separate hypothesis only at high returns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Front
open Sketch

open scoped ComplexConjugate Classical

open Sketch.Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

variable {D : Finset (Rot E)} {Q H r q : ℕ} {ε θ : ℝ} {w : Labels E → ℂ}

structure ReturnRule (J : E →L[ℝ] E) (H Q : ℕ) (ε : ℝ) (V : Rot E) : Prop where
  central : Commute J (op V)
  flat : ∀ j ≤ Q, 1/100 < bias J (V^j) → FlatPowers J (V^j) H ε

def ReturnFamily {I : Type} (J : E →L[ℝ] E) (H Q : ℕ) (ε : ℝ) (S : Finset I)
    (f : I → Rot E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ReturnRule J H Q ε ((f x)⁻¹*f y)

theorem detect_first (a : ReturnRule J H Q ε V)
    (p : Phases J V w) (start : bias J V ≤ 1/100)
    (high : ∃ j ∈ Icc 1 Q, 1/100 < bias J (V^j)) :
    ∃ r, 2 ≤ r ∧ r ≤ Q ∧ Moments w H r ε := by
  let u := (Icc 1 Q).filter (fun j => 1/100 < bias J (V^j))
  have ne : u.Nonempty := by
    obtain ⟨j,hj,g⟩ := high
    exact ⟨j,mem_filter.mpr ⟨hj,g⟩⟩
  let r := u.min' ne
  obtain ⟨hr,h⟩ := mem_filter.mp (show r ∈ u from min'_mem u ne)
  obtain ⟨rp,rq⟩ := mem_Icc.mp hr
  have n : r ≠ 1 := by
    intro e
    rw [e,pow_one] at h
    exact h.not_ge start
  refine ⟨r,by omega,rq,p.moments ?_ (a.flat r rq h)⟩
  intro j jp hj
  exact le_of_not_gt fun g => hj.not_ge (min'_le u j (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨jp,by omega⟩,g⟩))


end Front
end BGT.Gap.Power.Rotations
