/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SparseAd

/-! A vector moved by at most delta under one rotation moves by at most L times delta under the average of its first L powers. -/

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

variable {x y z : E} {r δ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem iterate_motion (h : ‖U x-x‖ ≤ δ) (n : ℕ) :
    ‖(U^n) x-x‖ ≤ (n:ℝ)*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
    change ‖(U^n) (U x)-x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((U^n) x) _).trans (add_le_add ?_ ih)
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact h

omit [FiniteDimensional ℝ E] in
theorem motion_mean (l : 0 < L) (h : ‖U x-x‖ ≤ δ) :
    ‖((L:ℝ)⁻¹ • ∑ k ∈ range L, op (U^k)) x-x‖ ≤ (L:ℝ)*δ := by
  have lp : (0:ℝ) < L := by positivity
  have p : 0 ≤ δ := (norm_nonneg _).trans h
  have g : ∑ _ ∈ range L, x = (L:ℝ) • x := by
    rw [sum_const,card_range,Nat.cast_smul_eq_nsmul]
  have e : (L:ℝ)⁻¹ • (∑ _ ∈ range L, x) = x := by
    rw [g,smul_smul,inv_mul_cancel₀ lp.ne',one_smul]
  rw [smul_apply,sum_apply]
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ lp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range L, (L:ℝ)*δ := by
      apply sum_le_sum
      intro i hi
      exact (iterate_motion h i).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (mem_range.mp hi).le) p)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem ad_motion {v : E ⊗[ℝ] E} (l : 0 < L) (h : ‖adRot V v-v‖ ≤ δ) :
    ‖adAverage V L v-v‖ ≤ (L:ℝ)*δ := by
  simpa only [adAverage,adSum,map_pow adRot] using motion_mean l h

end Sketch
end BGT.Gap.Power.Rotations
