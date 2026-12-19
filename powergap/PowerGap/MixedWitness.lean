/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedEntry
public import PowerGap.AdResidual

/-! One of the four ordinary entries controls the mixed correlation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

variable {Q : Submodule ℝ E} {p w : E}

theorem bracket_rectangle (A B C D : E →L[ℝ] E) (p w : E) (R S : Rot E) :
    bracketEntry (A-B) (C-D) p w R S = bracketEntry A C p w R S -
      bracketEntry B C p w R S - (bracketEntry A D p w R S - bracketEntry B D p w R S) := by
  simp only [bracketEntry,lieDelta,back_sub,mul_sub,sub_mul,sub_apply,inner_sub_left]
  ring

theorem four_entries {a b c d y : ℝ} (h : a-b-(c-d) = -4*y) :
    y^2 ≤ a^2 ∨ y^2 ≤ b^2 ∨ y^2 ≤ c^2 ∨ y^2 ≤ d^2 := by
  by_contra! w
  obtain ⟨e,f,g,k⟩ := w
  have u := congrArg (· * y) h
  nlinarith only [e,f,g,k,u,sq_nonneg (a+y),sq_nonneg (b-y),sq_nonneg (c-y),sq_nonneg (d+y)]

theorem mixed_witness (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      ⟪R.symm (offLine J K M x),S.symm (offLine J K (adjoint M) x)⟫^2 ≤
        (bracketEntry (back g M) (back k M) p w R S)^2 := by
  obtain ⟨p,w,g,k,e,u,v,i⟩ := bracket_mixed s f n M R S d
  rw [reflectGap,back_sub,back_sub,← back_chain,← back_chain,bracket_rectangle] at i
  have a := field_sign s f
  rcases four_entries i with j|j|j|j
  · exact ⟨p,w,g,k,e,u,v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,v,j⟩
  · exact ⟨p,w,_,_,e,u,a.product v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,a.product v,j⟩

end Sketch
end BGT.Gap.Power.Rotations
