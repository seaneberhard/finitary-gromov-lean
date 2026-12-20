/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Peel
public import PowerGap.FlatPair

/-! A single recording fixes every vector of the chosen two-slot space on a common rigid subfamily. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Submodule ℝ E} {Y W : E ⊗[ℝ] E} {M J K : E →L[ℝ] E} {r : ℕ} {δ ε : ℝ}
  {I : Type} {s : Finset I} {U : I → Rot E} {τ : ℝ}

set_option exponentiation.threshold 25000000

theorem paired_rebase (A B C : Rot E) (X : E ⊗[ℝ] E) :
    ‖X - congrIsometry (B⁻¹*C) (B⁻¹*C) X‖ =
    ‖congrIsometry (A⁻¹*B) (A⁻¹*B) X - congrIsometry (A⁻¹*C) (A⁻¹*C) X‖ := by
  let R := congrIsometry (A⁻¹*B) (A⁻¹*B)
  have q : R (congrIsometry (B⁻¹*C) (B⁻¹*C) X) =
      congrIsometry (A⁻¹*C) (A⁻¹*C) X := by
    apply mat_injective
    unfold R
    rw [mat_act,mat_act,mat_act,← act_mul,mul_assoc,mul_inv_cancel_left]
  rw [← R.norm_map (X - _),map_sub,q]

theorem ScalarCells.pair_cell [Finite I] {w l : ℕ} {H : Submodule ℝ (E ⊗[ℝ] E)}
    {η β γ : ℝ} (a : ScalarCells s U J K r w τ β η)
    (fixed : ∀ b ∈ s, Fixed s (fun i => congrIsometry ((U b)⁻¹*U i) ((U b)⁻¹*U i))
      H.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ γ)
    (room : (l+3)*(finrank ℝ H)^2 ≤ w) :
    ∃ u : Finset I, ∃ V : I → Rot E, Rigid u (fun i => op (V i)) r τ ∧
      ∀ Y ∈ H, ‖Y‖ = 1 → ∀ i ∈ u, ‖Y - congrIsometry (V i) (V i) Y‖ ≤ γ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record (fixed z hz) dp fit room
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  refine ⟨u,fun i => (U b)⁻¹*U i,(ok b hb).1,fun Y hy ny i hi => ?_⟩
  rw [paired_rebase (U z)]
  exact (h _ (sub hb) _ (sub hi) (same _ hb _ hi) ⟨Y,hy⟩).trans_eq
    (by rw [show ‖(⟨Y,hy⟩ : H)‖ = 1 from ny,mul_one])

end Sketch
end BGT.Gap.Power.Rotations
