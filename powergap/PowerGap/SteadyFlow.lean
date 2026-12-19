/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SteadyMask
public import PowerGap.GramFlow

/-! Split off the empty remainder before estimating the marked recursion. -/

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

theorem masked_incident [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (h : Aligned b q (forbidden J K Q)) (g : HarmAt b J K T i) (p : 0 ≤ β)
    {w : ℝ} (cheap : energy (slotGate qᶜ i T) ≤ w) :
    weight β (omitOne i (incident b J K q T i)) ≤
      β*(4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2*
        (w^2 + weight β (surplus (values q T)))) := by
  let r := 4*((qᶜ.card+Fintype.card I:ℝ)*(finrank ℝ E:ℝ)⁻¹)^2
  let f := up (owed b J K q T i)
  rw [← down_owed,down_weight]
  apply mul_le_mul_of_nonneg_left _ p
  have emp : f ∅ ≤ r*w^2 := (masked_fee s pos h g ∅).trans
    (mul_le_mul_of_nonneg_left ((cut_energy _ _ _).trans
      (pow_le_pow_left₀ (by unfold energy; positivity) cheap 2)) (by positivity))
  have rest : weight β (surplus f) ≤ r*weight β (surplus (values q T)) := by
    rw [← weight_mul]
    apply weight_le p
    intro S
    by_cases he : S = ∅
    · simp [he,surplus]
    simp only [surplus,ite_eq_right he]
    exact harmonic_fee s pos h g S
  rw [weight_surplus] at rest
  change weight β f ≤ r*_
  rw [mul_add]
  linarith only [rest,emp]

theorem steady_sum [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    {r w : ℝ} (fee : weight (2*β) (omitOne i (incident b J K q T i)) ≤ 2*β*(r*w)) (p : 0 ≤ β) :
    weight β (surplus (mark i (values q T))) ≤
      256*(2*β*(r*w)) +
      32*(finrank ℝ E:ℝ)⁻¹*(β*((Fintype.card I:ℝ)*weight β (mark i (values q T))) +
        2*weight (2*β) (surplus (values q T))) + weight β (dust (I := I) H) := by
  have a := weight_le p (branch s pos g norm err i)
  rw [weight_add,weight_add,weight_mul,weight_mul,weight_add,weight_mul] at a
  have w := (weight_card p (incident_omit_pos b J K q T i)).trans
    fee
  have v := weight_card p (surplus_pos (values_pos q T))
  have z := down_const p (mark_pos i (values_pos q T))
  exact a.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add z (mul_le_mul_of_nonneg_left v (by norm_num)))
      (by positivity))) le_rfl)


end CutGram

end Sketch
end BGT.Gap.Power.Rotations
