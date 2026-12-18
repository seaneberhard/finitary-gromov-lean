/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommonFiber

/-! Refine the coarse net separately inside one conjugacy fiber. Its centers still satisfy the conjugacy constraint. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

variable [Nontrivial E] [DecidableEq (Rot E)]
  {a b c : Finset (Rot E)} {u : ℝ} {m : ℕ}

theorem fiber_cells (units : ScalarList J K) (ap : Apart a δ) (length : 0 < L)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 64*dR E^2*s ≤ δ)
    (p : 0 ≤ r) (small : 8*dR E^2*(2*r) ≤ 1) (radius : √(dR E)*u ≤ r) (up : 0 ≤ u)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*u →
      OnPairs J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖))
    (cut : ‖edges (forbidden J K Q) * adAverage W L * Hᗮ.starProjection‖ ≤ 1/2)
    (room : 8*((L:ℝ)*(2*ε)) ≤ δ) (orbit : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ ε) :
    ∃ b ⊆ a, Apart b (max δ u) ∧
      a.card ≤ 2^(l*(finrank ℝ H+4*finrank ℝ E))*b.card := by
  obtain ⟨b,n⟩ := rot_net a up
  obtain ⟨f,h⟩ := n.assign
  refine ⟨b,n.subset,fun X x Y y ne => max_lt (ap X (n.subset x) Y (n.subset y) ne)
    (n.apart X x Y y ne),?_⟩
  refine card_le_mul_card_image_of_maps_to (f := f) (fun V v => (h _ v).1) _ ?_
  intro X hx
  refine refine_joint (U := X) units (ap.restrict (filter_subset _ _)) length sn fit low p
    small radius ?_ ?_ cut room ?_
  · intro Y y
    obtain ⟨v,w⟩ := mem_filter.mp y
    rw [← w]
    exact (h _ v).2
  · intro Y y Z z
    exact pair _ (mem_filter.mp y).1 _ (mem_filter.mp z).1
  intro V v
  rw [two_mul]
  exact (separation_tri _ (turn W U) _).trans
    (add_le_add ((separation_symm _ _).le.trans (orbit X (n.subset hx))) (orbit V (mem_filter.mp v).1))

end Sketch
end BGT.Gap.Power.Rotations
