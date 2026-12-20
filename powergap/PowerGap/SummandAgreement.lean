/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandAxes
public import PowerGap.LocalChunkCell
public import PowerGap.SummandMass
public import PowerGap.SummandMean

/-! Return to the original rotations on the union of selected axes. -/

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

theorem column_agreement
    (sub : ∀ X ∈ B₀, X ∈ subspaceGroup (axesIn N c))
    (cell : Cluster (fun i => actionAt (axesIn N c i)) univ B₀ (1/2000+1/2000))
    (fit : 2*σ+1/1000 ≤ 1/2)
    {L T₀ : Rot P} (a : L ∈ B₀) (b : T₀ ∈ B₀)
    (s : Shadows P.subtypeₗᵢ U L σ) (t : Shadows P.subtypeₗᵢ V T₀ σ)
    {i : Spectrum.Axis P} (hi : i ∈ c.biUnion id) :
    ‖U (P.subtypeₗᵢ (angleBasis N i))-V (P.subtypeₗᵢ (angleBasis N i))‖ ≤ 1/2 := by
  obtain ⟨j,hj,ij⟩ := mem_biUnion.mp hi
  have u : angleBasis N i ∈ axesIn N c ⟨j,hj⟩ :=
    Submodule.subset_span ⟨⟨i,ij⟩,rfl⟩
  have v := action_column (sub _ a) (sub _ b)
    (cell ⟨j,hj⟩ (mem_univ _) L a T₀ b) u
  let x := angleBasis N i
  have k := three_distances (U (P.subtypeₗᵢ x)) (V (P.subtypeₗᵢ x))
    (P.subtypeₗᵢ (L x)) (P.subtypeₗᵢ (T₀ x))
  rw [← map_sub P.subtypeₗᵢ,P.subtypeₗᵢ.norm_map] at k
  have eq : ‖x‖ = 1 := (angleBasis N).orthonormal.norm_eq_one i
  refine k.trans ((add_le_add (add_le_add (s x) v) (t x)).trans ?_)
  change σ*‖x‖+(1/2000+1/2000)*‖x‖+σ*‖x‖ ≤ 1/2
  rw [eq]
  linarith only [fit]

theorem axes_count (f : Spectrum.Selection (angleValues N) g m c) :
    c.card*m ≤ (c.biUnion id).card := by
  rw [card_biUnion f.disjoint,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => (f.dims j hj).1

end Sketch
end BGT.Gap.Power.Rotations
