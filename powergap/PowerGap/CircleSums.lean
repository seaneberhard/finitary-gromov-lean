/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningWord

/-! Geometric sums and powering estimates on the unit circle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {x y : ℂ} {H : ℕ}

theorem self (u : ‖x‖ = 1) : x*conj x = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u,one_pow,Complex.ofReal_one]

theorem shift (u : ‖y‖ = 1) (x : ℂ) : ‖x*conj y - 1‖ = ‖x - y‖ := by
  calc
    _ = ‖(x-y)*conj y‖ := by rw [sub_mul,self u]
    _ = _ := by rw [norm_mul,Complex.norm_conj,u,mul_one]

theorem unit_mul (a : ‖x‖ = 1) (b : ‖y‖ = 1) : ‖x * conj y‖ = 1 := by
  rw [norm_mul,Complex.norm_conj,a,b,one_mul]

theorem powers_lip (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ n*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y^n*x) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) a).trans ih
    rw [← mul_sub,norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) b)

theorem sum_bound (a : ‖x‖ = 1) (H : ℕ) :
    ‖∑ i ∈ range H, x^i‖ * ‖x-1‖ ≤ 2 := by
  rw [← norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,a,one_pow,norm_one]
  norm_num

theorem sum_lower (a : ‖x‖ = 1) (close : (H : ℝ)*‖x-1‖ ≤ 1/2) :
    (H : ℝ)/2 ≤ ‖∑ i ∈ range H, x^i‖ := by
  have h : ‖(∑ i ∈ range H, x^i) - ∑ _i ∈ range H, (1:ℂ)‖ ≤
      ∑ _i ∈ range H, (1:ℝ)/2 := by
    rw [← sum_sub_distrib]
    refine norm_sum_le_of_le _ ?_
    intro i hi
    have u := powers_lip a.le (norm_one (α := ℂ)).le i
    rw [one_pow] at u
    exact u.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (mem_range.mp hi).le) (norm_nonneg _)).trans close)
  rw [norm_sub_rev,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  have g := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_natCast] at g
  linarith only [g]

theorem invert_power (a : ‖x‖ = 1) (b : ‖y‖ = 1) (p : 0 < H)
    (close : (H : ℝ)*‖x-y‖ ≤ 1/2) : ‖x-y‖ ≤ 2*‖x^H-y^H‖ := by
  have t : (1:ℝ) ≤ H := by exact_mod_cast p
  let z := x * conj y
  have u : (H : ℝ)*‖z-1‖ ≤ 1/2 := by unfold z; rw [shift b]; exact close
  have e := mul_le_mul_of_nonneg_right (sum_lower (unit_mul a b) u) (norm_nonneg (z-1))
  rw [← norm_mul,geom_sum_mul] at e
  unfold z at e
  rw [shift b,mul_pow,← map_pow,shift (by rw [norm_pow,b,one_pow])] at e
  nlinarith only [e,t,norm_nonneg (x-y)]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
