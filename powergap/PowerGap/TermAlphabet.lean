/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermAdjust
public import PowerGap.TermLift

/-! Collect the corrected restrictions into a separated family. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {F₀ G₀ : Finset (Rot P)}

variable {c : Finset (Finset (Spectrum.Axis P))}

omit [DecidableEq (Rot E)] in
theorem adjusted_alphabet
    (a : ∀ X ∈ S, MatchWord T P L X ε δ) (sep : UDSeparated S θ)
    (f : Spectrum.Selection (angleValues L) g m c)
    (pos : 0 < g) (fit : dR P^2*(g⁻¹*ε) ≤ η) (small : (c.card+1:ℝ)*(2*η) ≤ 1/2)
    (ep : 0 ≤ ε) (dp : 0 ≤ δ)
    (cost : ε+δ+4*(c.card+1:ℝ)*η ≤ σ)
    (sp : 0 ≤ σ) (rp : 0 ≤ ρ) (room : 4*σ+ρ ≤ θ) :
    ∃ A : Finset (Rot P), A.card = S.card ∧ UDSeparated A ρ ∧
      (∀ X ∈ A, X ∈ subspaceGroup (axesIn L c)) ∧
      (∀ X ∈ A, X ∈ subspaceGroup (tailAxes L c)) ∧
      ∀ X ∈ A, ∃ U ∈ T, Both P U X 1 σ := by
  choose F' y z w r using fun X : S =>
    (a _ X.property).adjust f pos fit small ep dp cost
  have e := adjusted_injective (s:=univ) (A:=fun X : S => X.val) (F':=F')
    (fun X _ => w X) (fun X _ Y _ h => sep _ X.property _ Y.property
      (fun v => h (Subtype.ext v))) sp rp room
  rw [card_univ,Fintype.card_coe] at e
  refine ⟨univ.image F',e.1,e.2,?_,?_,?_⟩
  · intro X x
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    exact y _
  · intro X x
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    exact z _
  intro X x
  obtain ⟨i,_,rfl⟩ := mem_image.mp x
  exact r _

end Sketch
end BGT.Gap.Power.Rotations
