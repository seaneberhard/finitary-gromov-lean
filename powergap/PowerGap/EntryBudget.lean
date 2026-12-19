/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BracketLaw
public import PowerGap.CoordinateRows

/-! Dimension cost for an adaptive commutator entry. -/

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

theorem finite_from_list {I : Type} {D : Submodule ℝ (I → ℝ)} {m : ℕ} (h : HasList D m) :
    FiniteDimensional ℝ D := by
  obtain ⟨A,_,u,rfl,_⟩ := h
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range u)

theorem bracket_budget (μ : Law E) (g : Rot E → Rot E → ℝ) {c : ℝ} (pos : 0 ≤ c)
    (h : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms, ∃ A B : E →L[ℝ] E, ∃ x z : E,
      g r.2 s.2 ≤ (bracketEntry A B x z r.2 s.2)^2 ∧
      twoDraw μ (fun R S => (bracketEntry A B x z R S)^2) ≤ c) :
    twoDraw μ g ≤ ((finrank ℝ E:ℝ)^2+1)^4*c := by
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨W,a,_,w⟩ := coordinate_space (fun p : Rot E × Rot E => p.1) e
  obtain ⟨T,b,_,v⟩ := coordinate_space (fun p : Rot E × Rot E => p.2) e
  have l := (a.mul a).mul (b.mul b)
  have := finite_from_list l
  refine (restricted_bracket_bound μ W T w v g pos h).trans
    (mul_le_mul_of_nonneg_right ?_ pos)
  have d := l.bound
  rw [Fintype.card_fin] at d
  exact_mod_cast d.trans_eq (show (_ : ℕ) = (finrank ℝ E ^ 2 + 1)^4 by ring)

end Sketch
end BGT.Gap.Power.Rotations
