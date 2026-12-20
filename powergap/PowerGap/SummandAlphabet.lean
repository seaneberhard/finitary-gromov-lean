/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandCells
public import PowerGap.PlaneSeparate
public import PowerGap.PlaneRestrictions

/-! Correct the letters of a single cell and lift the locally generated alphabet. -/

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


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ : Finset (Rot E)}

variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot P)] {ω ξ : ℝ} {B : Finset a₀}

set_option maxHeartbeats 700000 in
theorem PlaneBounds.alphabet
    (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (f : Spectrum.Selection (angleValues N) g m c)
    (pos : 0 < g) (sm : ε < 1) (fit : dR P^2 * (g⁻¹ * (9*ε)) ≤ ξ)
    (small : c.card*(2*ξ) ≤ 1/2) (cost : 2*ε+4*c.card*ξ ≤ ω)
    (nonneg : 0 ≤ ω) (le : ω ≤ σ) (len : (k:ℝ)*ω ≤ σ)
    (one : 1 ∈ T) (sym : T⁻¹ = T) (incl : T ⊆ D) (inside : T^k ⊆ D)
    (y : W ∈ D) (v : Shadows P.subtypeₗᵢ W N (2*ε))
    (a : Apart a₀ 1) (sub : ∀ Y ∈ a₀, U⁻¹*Y ∈ T)
    (same : ∀ V ∈ B, NearOn ((W*(U⁻¹*V.val))⁻¹*(U⁻¹*V.val*W)) 1 (r+r) (3*η)) :
    ∃ F : Finset (Rot P), F.card = B.card ∧ (∀ X ∈ F, X ∈ subspaceGroup (axesIn N c)) ∧
      (∀ X ∈ (addInverses F)^k, ∃ Z ∈ D, Shadows P.subtypeₗᵢ Z X σ) ∧ UDSeparated F d := by
  let R := fun X : B => U⁻¹*X.val.val
  have u (X : B) : R X ∈ T := sub _ X.val.property
  choose A h s using fun X : B => p.plane.adjust (incl (u X)) v
    (p.bracket _ (incl (u X)) _ y) (same _ X.property) p.pos sm f pos fit small cost
  have far (X : B) (_ : X ∈ univ) (Y : B) (_ : Y ∈ univ) (ne : X ≠ Y) :
      1 < separation (R X) (R Y) := by
    rw [show R X = U⁻¹*X.val.val from rfl,show R Y = U⁻¹*Y.val.val from rfl,separation_left]
    exact a _ X.val.property _ Y.val.property (fun z => ne (Subtype.ext (Subtype.ext z)))
  obtain ⟨b,z⟩ := p.injective (fun X _ => shadows_relax (s X) le) far
  rw [card_univ,Fintype.card_coe] at b
  refine ⟨univ.image A,b,?_,lifted_alphabet one sym nonneg ?_ inside len,z⟩
  · intro X x
    obtain ⟨Y,_,rfl⟩ := mem_image.mp x
    exact h Y
  intro X x
  obtain ⟨Y,_,rfl⟩ := mem_image.mp x
  exact ⟨R Y,u Y,s Y⟩

end Sketch
end BGT.Gap.Power.Rotations
