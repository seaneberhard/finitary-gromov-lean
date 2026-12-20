/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadMix
public import PowerGap.LawCost

/-! Numerical costs of contraction by repeated convolution and restarts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

section
variable {w : ℝ}

theorem restart_small (h : 100 ≤ w) :
    0 < w⁻¹ ∧ w⁻¹ ≤ 1/100 ∧ 0 < (w^5)⁻¹ ∧ (w^5)⁻¹ ≤ 1/2 ∧
    (w^5)⁻¹ ≤ w⁻¹ ∧ 20*(w^5)⁻¹ ≤ w⁻¹*(w⁻¹)^2 := by
  have wp : 0 < w := by linarith
  have hi : w ≤ w^5 := le_self_pow₀ (by linarith) (by decide)
  refine ⟨by positivity,by rw [one_div];exact inv_anti₀ (by norm_num) h,by positivity,
    by rw [one_div];exact inv_anti₀ (by norm_num) (by linarith),inv_anti₀ wp hi,?_⟩
  rw [← pow_succ' (w⁻¹) 2,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  rw [show w^5=w^3*w^2 by ring,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  exact (by linarith : 20 ≤ w).trans (le_self_pow₀ (by linarith) (by decide))

theorem restart_decay (n : ℕ) (h : 100 ≤ (n:ℝ)) :
    (1-((n:ℝ)^5)⁻¹)^(n^6) ≤ (n:ℝ)⁻¹ := by
  let θ := ((n:ℝ)^5)⁻¹
  obtain ⟨_,_,p,s,_,_⟩ := restart_small h
  have np : 0 < (n:ℝ) := by linarith only [h]
  have tp : 0 < θ := p
  have t : 0 ≤ 1-θ := by unfold θ; linarith only [s]
  have a : (n:ℝ) ≤ (1+θ)^(n^6) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith only [tp] : -2 ≤ θ) (n^6))
    rw [Nat.cast_pow,pow_succ' (n:ℝ) 5]
    unfold θ
    rw [mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
    linarith
  change (1-θ)^(n^6) ≤ (n:ℝ)⁻¹
  rw [← one_div,le_div_iff₀ np]
  refine (mul_le_mul_of_nonneg_left a (pow_nonneg t _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (by nlinarith only [sq_nonneg θ])

theorem restart_length {l d : ℕ} (lo : 100 ≤ n) (le : l ≤ n) (small : d ≤ n) :
    n^5*((5*l+2)*d^2+0+1) ≤ n^9 := by
  rw [show n^9=n^5*n^4 by ring]
  apply Nat.mul_le_mul_left
  have p : 1 ≤ n^2 := one_le_pow₀ (by omega)
  have r : 5*l+3 ≤ n^2 := (show 5*l+3 ≤ 100*n by omega).trans
    ((Nat.mul_le_mul_right _ lo).trans_eq (sq _).symm)
  rw [show n^4=n^2*n^2 by ring]
  have k' := Nat.mul_le_mul_right (5*l+2 : ℕ) (Nat.pow_le_pow_left small 2)
  have u := Nat.mul_le_mul_right (n^2) r
  rw [show 5*l+3=5*l+2+1 by omega,add_mul,one_mul] at u
  rw [mul_comm (d^2),mul_comm (n^2) (5*l+2)] at k'
  omega
end
end Sampling

end Sketch
end BGT.Gap.Power.Rotations
