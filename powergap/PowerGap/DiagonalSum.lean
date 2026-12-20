/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiagonalTests
public import PowerGap.GramUnmarked

/-! Keep the squared energy of the restricted tensor in the sum over all subsets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {H : ℕ} {β ε : ℝ} {T : (I → D) → ℝ}

theorem restricted_square [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (ord : Fintype.card I ≤ finrank ℝ E) (p : 0 ≤ β)
    (small : ordinaryCost β (finrank ℝ E) (Fintype.card I) ≤ 1/2)
    {u : ℝ} (cheap : energy T ≤ u) :
    weight β (values q T) ≤ 2*(u^2 + weight β (dust (I := I) H)) := by
  have a := ordinary s pos g norm err ord p
  rw [weight_surplus] at a
  have e : values q T ∅ ≤ u^2 :=
    (cut_energy _ _ _).trans (pow_le_pow_left₀ (ep T) cheap _)
  have w := mul_le_mul_of_nonneg_right small (weight_pos p (values_pos q T))
  linarith only [a,e,w]

theorem diagonal_incident [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (g : HarmAt b J K T i) (p : 0 ≤ β)
    {w : ℝ} (cheap : weight β (values q (slotGate qᶜ i T)) ≤ w) :
    weight β (omitOne i (incident b J K q T i)) ≤
      β*(4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*w) := by
  rw [← down_owed,down_weight]
  refine mul_le_mul_of_nonneg_left ?_ p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cheap (by positivity :
    0 ≤ 4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2))
  rw [← weight_mul]
  exact weight_le p (masked_fee s pos h g)
end CutGram

end Sketch
end BGT.Gap.Power.Rotations
