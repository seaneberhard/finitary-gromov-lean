/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RectangleRecord
public import PowerGap.PairCell

/-! A common subfamily fixing any chosen part of a nearly invariant pair space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K : E →L[ℝ] E} {r : ℕ} {δ τ : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E}

theorem ScalarCells.pair_rectangle [Finite I] {w l : ℕ} {H G : Submodule ℝ (E ⊗[ℝ] E)}
    {η β γ : ℝ} (a : ScalarCells s U J K r w τ β η)
    (fixed : ∀ b ∈ s, Fixed s (fun i => congrIsometry ((U b)⁻¹*U i) ((U b)⁻¹*U i))
      H.starProjection δ)
    (subspace : G ≤ H) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ γ)
    (room : (l+3)*(finrank ℝ G * finrank ℝ H) ≤ w) :
    ∃ u : Finset I, ∃ V : I → Rot E, Rigid u (fun i => op (V i)) r τ ∧
      ∀ Y ∈ G, ‖Y‖ = 1 → ∀ i ∈ u, ‖Y - congrIsometry (V i) (V i) Y‖ ≤ γ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record_rectangle (fixed z hz) subspace fit room
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  refine ⟨u,fun i => (U b)⁻¹*U i,(ok b hb).1,fun Y hy ny i hi => ?_⟩
  rw [paired_rebase (U z)]
  exact (h _ (sub hb) _ (sub hi) (same _ hb _ hi) ⟨Y,hy⟩).trans_eq
    (by rw [show ‖(⟨Y,hy⟩ : G)‖ = 1 from ny,mul_one])

end Sketch
end BGT.Gap.Power.Rotations
