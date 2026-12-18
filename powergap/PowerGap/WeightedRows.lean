/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Means

/-! Weight row m by 4⁻ᵐ when choosing a simultaneous sample. The resulting error grows like 2ᵐ, which the convolution argument can absorb. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

def rowWeight (m : ℕ) : ℝ := (((2:ℝ)^m)^2)⁻¹

theorem rowWeight_pos (m : ℕ) : 0 < rowWeight m := by unfold rowWeight; positivity

theorem rowWeight_sum (L : ℕ) : ∑ m ∈ range L, rowWeight m ≤ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have step (m : ℕ) : rowWeight (m+1) = rowWeight m / 4 := by
      rw [rowWeight,rowWeight,pow_succ (2:ℝ) m,mul_pow,mul_inv]
      ring
    rw [sum_range_succ']
    simp_rw [step]
    rw [← sum_div,show rowWeight 0 = 1 by norm_num [rowWeight]]
    linarith

theorem rowWeight_bound {L : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (p : 0 ≤ a) (h : ∀ m, f m ≤ a) :
    ∑ m ∈ range L, rowWeight m * f m ≤ 2*a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rowWeight_sum L) p)
  rw [sum_mul]
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (rowWeight_pos m).le

theorem rowWeight_extract {m : ℕ} {x y z ε : ℝ} (a : rowWeight m * x ≤ y) (b : 0 ≤ z) (c : y*z ≤ ε^2) :
    x*z ≤ (ε*2^m)^2 := by
  have h := (mul_le_mul_of_nonneg_right a b).trans c
  rw [rowWeight,mul_assoc,inv_mul_le_iff₀ (by positivity : 0 < ((2:ℝ)^m)^2)] at h
  rw [mul_pow,mul_comm (ε^2)]
  exact h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_mean (law : Law E) (c : ℝ) (f : Rot E → ℝ) :
    law.mean (fun U => c*f U) = c * law.mean f := by
  simp only [Law.mean,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Sketch
end BGT.Gap.Power.Rotations
