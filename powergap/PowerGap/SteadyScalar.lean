/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SteadyMask
public import PowerGap.GramOption
public import PowerGap.Raw

/-! The first covariance bounds the energy on the excluded coordinates. -/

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

theorem gate_raw (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (w : Finset D) :
    energy (slotGate w none (scalars b v)) ≤ w.card * ‖mat (raw v)‖ := by
  rw [energy,← (optionSlots I D).symm.sum_comp,Fintype.sum_prod_type]
  change ∑ a, ∑ x, (gate w a * ⟪v x,b a⟫)^2 ≤ _
  have e (a : D) : ∑ x, (gate w a * ⟪v x,b a⟫)^2 =
      if a ∈ w then ⟪mat (raw v) (b a),b a⟫ else 0 := by
    by_cases h : a ∈ w <;> simp [gate,h,mat_inner,raw,sum_inner,inner_tmul,sq]
  simp only [e,← sum_filter,filter_mem_eq_inter,univ_inter]
  apply (sum_le_sum (g := fun _ => ‖mat (raw v)‖) fun a _ => ?_).trans_eq
  · rw [sum_const,nsmul_eq_mul]
  exact (real_inner_le_norm _ _).trans (by
    rw [b.orthonormal.1 a,mul_one]
    exact ((mat (raw v)).le_opNorm (b a)).trans_eq (by rw [b.orthonormal.1 a,mul_one]))

theorem gate_flat (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (w : Finset D)
    (pos : 0 < finrank ℝ E) (flat : (finrank ℝ E:ℝ)*‖mat (raw v)‖ ≤ 10) :
    energy (slotGate w none (scalars b v)) ≤ 10*w.card*(finrank ℝ E:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr pos)]
  have m := mul_le_mul_of_nonneg_right (gate_raw b v w) (Nat.cast_nonneg (finrank ℝ E) : (0:ℝ) ≤ _)
  linarith only [m,mul_le_mul_of_nonneg_left flat (Nat.cast_nonneg w.card)]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
