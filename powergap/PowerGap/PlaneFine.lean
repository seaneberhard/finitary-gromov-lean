/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneBounds
public import PowerGap.ArcLabels
public import PowerGap.LocalChunkBridge

/-! Recording phases of original relative words bounds fine-scale packings in a small ball on the plane. -/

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

variable [Nontrivial E] [DecidableEq (Rot E)]
variable {σ τ d : ℝ} {L N : Rot P} {B₀ : Finset (Rot P)}

omit [Nontrivial E] in
theorem PlaneBounds.aligned (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (a : U ∈ D) (b : V ∈ D)
    (w : Shadows P.subtypeₗᵢ U L σ) (v : Shadows P.subtypeₗᵢ V N σ)
    (near : NearOn (U⁻¹*V) 1 (r+r) (3*η)) : ud L N ≤ τ := by
  have k := p.plane.active _ (p.pair U a V b) near
  have z := p.price
  have s : Shadows P.subtypeₗᵢ (U⁻¹*V) (L⁻¹*N) (σ+σ) := w.symm.mul v
  have c := shadows_unit s k (by positivity) p.pos
  rw [ud.unit_rel] at c
  exact c.trans (le_trans (by linarith only [z]) p.slack)

theorem PlaneBounds.fine (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (lift : ∀ X ∈ B₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ) :
    FineCells B₀ τ d (2^((l+3)*2)) := by
  intro F sub sep X x close
  choose R a w using fun Y : F => lift Y.val (sub Y.property)
  let Z : F := ⟨X,x⟩
  let f := fun Y : F => (R Z)⁻¹*R Y
  have c (Y : F) (_ : Y ∈ univ) : f Y ∈ C := p.diff _ (a Z) _ (a Y)
  have h (Y : F) (_ : Y ∈ univ) : 1/100 < bias J (f Y) := by
    have s : Shadows P.subtypeₗᵢ (f Y) (X⁻¹*Y.val) (σ+σ) := (w Z).symm.mul (w Y)
    have pos := p.price
    have rad := p.radius
    apply shadows_high J s _ p.plane.codim (by positivity) p.large
    rw [ud.unit_rel,ud.symm]
    exact close _ Y.property
  obtain ⟨g,num,eq⟩ := p.arc.labels c h
  have inj : Set.InjOn g (univ : Finset F) := by
    intro Y hy W hw e
    have n := eq Y hy W hw e
    unfold f at n
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at n
    by_contra ne
    exact (sep _ Y.property _ W.property (fun t => ne (Subtype.ext t))).not_ge
      (p.aligned (a Y) (a W) (w Y) (w W) n)
  rwa [card_image_of_injOn inj,card_univ,Fintype.card_coe] at num

end Sketch
end BGT.Gap.Power.Rotations
