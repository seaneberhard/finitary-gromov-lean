/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramBranch
public import PowerGap.GramUnmarked

/-! Summing the marked recursion. A change of weight pays the factor for the number of partners. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

theorem marked_sum [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    {r : ℝ} (fee : Fee b J K q T i r) (p : 0 ≤ β) :
    weight β (surplus (mark i (values q T))) ≤
      256*(2*β*(r*weight (2*β) (values q T))) +
      32*(finrank ℝ E:ℝ)⁻¹*(β*((Fintype.card I:ℝ)*weight β (mark i (values q T))) +
        2*weight (2*β) (surplus (values q T))) + weight β (dust (I := I) H) := by
  have a := weight_le p (branch s pos g norm err i)
  rw [weight_add,weight_add,weight_mul,weight_mul,weight_add,weight_mul] at a
  have w := (weight_card p (incident_omit_pos b J K q T i)).trans
    (weight_incident (by positivity : 0 ≤ 2*β) fee)
  have v := weight_card p (surplus_pos (values_pos q T))
  have z := down_const p (mark_pos i (values_pos q T))
  exact a.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add z (mul_le_mul_of_nonneg_left v (by norm_num)))
      (by positivity))) le_rfl)

omit [DecidableEq I] in
theorem weight_dust_le (H : ℕ) (p : 0 ≤ β) :
    weight β (dust (I := I) H) ≤ weight (2*β) (dust (I := I) H) := by
  have w : β ≤ 2*β := by linarith
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ p w S.card) (dust_pos _ _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
