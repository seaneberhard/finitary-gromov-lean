/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandAgreement
public import PowerGap.PlaneFine

/-! Lift a separated cluster to the original rotations, preserving its cardinality and separating its phases. -/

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


variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot E)] [Nontrivial E]

theorem PlaneBounds.return_cluster (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (f : Spectrum.Selection (angleValues N) g m c)
    (fit : 2*σ+1/1000 ≤ 1/2) (ok : τ ≤ d) (ne : B₀.Nonempty)
    (sub : ∀ X ∈ B₀, X ∈ subspaceGroup (axesIn N c))
    (lift : ∀ X ∈ B₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (sep : UDSeparated B₀ d)
    (cell : Cluster (fun i => actionAt (axesIn N c i)) univ B₀ (1/2000+1/2000)) :
    ∃ a ⊆ D, a.card = B₀.card ∧ a.Nonempty ∧
      (c.card:ℝ)*m ≤ 4*(dR E*meanScore a) ∧
      ∀ U ∈ a, ∀ V ∈ a, NearOn (U⁻¹*V) 1 (r+r) (3*η) → U = V := by
  choose R w h using fun X : B₀ => lift X.val X.property
  let s := (univ : Finset B₀).image R
  have inj : Function.Injective R := by
    intro X Y e
    have v := (h X).pullback (h Y) p.price (le_refl (0:ℝ)) (by rw [e,sub_self,norm_zero])
    have l := p.slack
    have n := p.price
    have m₀ := p.pos
    by_contra u
    exact (sep _ X.property _ Y.property (fun a => u (Subtype.ext a))).not_ge
      (v.trans (by linarith only [n,l,m₀,ok]))
  have eq : s.card = B₀.card := by
    rw [show s = univ.image R from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  have se := card_pos.mp (show 0 < s.card by rw [eq]; exact ne.card_pos)
  refine ⟨s,?_,eq,se,?_,?_⟩
  · intro U u
    obtain ⟨X,_,rfl⟩ := mem_image.mp u
    exact w X
  · have a : (c.card:ℝ)*m ≤ ((c.biUnion id).card : ℝ) := by exact_mod_cast axes_count f
    refine a.trans (score_columns P.subtypeₗᵢ (angleBasis N) (fun i hi =>
      mean_column se (by rw [P.subtypeₗᵢ.norm_map,(angleBasis N).orthonormal.norm_eq_one]) ?_))
    intro U u V v
    obtain ⟨X,_,rfl⟩ := mem_image.mp u
    obtain ⟨Y,_,rfl⟩ := mem_image.mp v
    exact column_agreement sub cell fit X.property Y.property (h X) (h Y) hi
  intro U u V v z
  obtain ⟨X,_,rfl⟩ := mem_image.mp u
  obtain ⟨Y,_,rfl⟩ := mem_image.mp v
  have b := (p.aligned (w X) (w Y) (h X) (h Y) z).trans ok
  exact congrArg R (Subtype.ext (by_contra fun t => (sep _ X.property _ Y.property t).not_ge b))

end Sketch
end BGT.Gap.Power.Rotations
