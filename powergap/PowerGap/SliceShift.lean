/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceWord

/-! Conjugates of short words use the same comparison window. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem slice_offset_shift (U V : Rot E) :
    ‖offset (U⁻¹*V*U)‖ ≤ ‖offset V‖ := by
  have e : offset (U⁻¹*V*U) = op U⁻¹*offset V*op U := by
    rw [offset,offset,mul_sub,sub_mul,mul_one,← map_mul op U⁻¹ U,inv_mul_cancel,map_one,
      map_mul,map_mul]
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul (norm_mul_le _ _) (norm_op U) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_op _)

variable {D F : Finset (Rot E)} {m L r : ℕ}

omit [FiniteDimensional ℝ E] in
theorem slice_conj_charge (one : 1 ∈ D) (sym : D⁻¹ = D) (sub : F ⊆ D^r)
    (le : L ≤ m) (u : U ∈ F^L) (v : V ∈ F) :
    U⁻¹*V*U ∈ D^(r*(m+m+1)) := by
  have a : U ∈ D^(r*m) := by
    rw [pow_mul]
    exact pow_subset_pow_right (one_mem_pow one) le (pow_subset_pow_left sub u)
  rw [show r*(m+m+1) = r*m+r+r*m by ring,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (word_inv sym a) (sub v)) a

omit [FiniteDimensional ℝ E] [Finite I] in
theorem slice_central (p : Central S R J)
    (sub : D ⊆ ((relatives S R)^L)^r) (u : U ∈ D^m) :
    Commute J (op U) := by
  have h := pow_subset_pow_left sub u
  rw [← pow_mul (relatives S R),← pow_mul] at h
  exact word_central p h

end Sketch
end BGT.Gap.Power.Rotations
