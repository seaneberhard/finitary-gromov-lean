/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdMoment

/-! The trace bound for the Gram matrix of the average of the first L conjugations. It is expressed on the real tensor square, including in the complex and quaternionic cases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

def adSum (V : Rot E) (L : ℕ) := ∑ j ∈ range L, op (adRot (V^j))

def adAverage (V : Rot E) (L : ℕ) := (L:ℝ)⁻¹ • adSum V L

theorem adSum_square (V : Rot E) (L : ℕ) :
    realTr (adjoint (adSum V L)*adSum V L) =
      ∑ i ∈ range L, ∑ j ∈ range L, adCorrelation V i j := by
  unfold adSum
  simp only [map_sum,sum_mul,mul_sum,ad_pair,adCorrelation]
  exact sum_comm

theorem realTr_scale_square (X : E →L[ℝ] E) (c : ℝ) :
    realTr (adjoint (c • X)*(c • X)) = c^2 * realTr (adjoint X*X) := by
  rw [map_smulₛₗ,starRingEnd_apply,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,
    map_smul,smul_eq_mul,sq]

theorem adAverage_square (V : Rot E) (L : ℕ) :
    realTr (adjoint (adAverage V L)*adAverage V L) =
      ((L:ℝ)⁻¹)^2 * ∑ i ∈ range L, ∑ j ∈ range L, adCorrelation V i j := by
  rw [adAverage,realTr_scale_square,adSum_square]

theorem Disc.Light.trace_bound [Nontrivial E] (h : Disc.Light L V) (l : 0 < L) :
    realTr (adjoint (adAverage V L)*adAverage V L) ≤ 2 * dR E^2 / (L:ℝ) := by
  rw [adAverage_square]
  refine (mul_le_mul_of_nonneg_left (h.pairs le_rfl) (sq_nonneg _)).trans_eq ?_
  have p : 0 < (L:ℝ) := by positivity
  field_simp

theorem adAverage_bound (V : Rot E) (L : ℕ) : ‖adAverage V L‖ ≤ 1 := by
  rw [adAverage,norm_smul,Real.norm_of_nonneg (by positivity)]
  have b : ‖adSum V L‖ ≤ (L:ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ))
      (fun _ _ => norm_op _)).trans_eq ?_)
    simp
  rcases Nat.eq_zero_or_pos L with rfl|p
  · simp
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq
    (inv_mul_cancel₀ (by positivity))

end Sketch
end BGT.Gap.Power.Rotations
