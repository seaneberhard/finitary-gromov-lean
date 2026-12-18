/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BiasLoss

/-! A logarithmic number of commutators suffices. Iterating the exact length map keeps the cost polynomial in t relative to the design length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t i j k : ℕ} {x y c : ℝ}

def biasSteps (t : ℕ) := 150*(Nat.log 2 t+1)*65950

theorem enough_steps (big : 600001 ≤ t) :
    1 ≤ (1+(1:ℝ)/200)^(biasSteps t)*invPower t 65950 := by
  rw [invPower,← div_eq_mul_inv,one_le_div (power_pos big _),biasSteps,pow_mul,pow_mul]
  have h : (2:ℝ) ≤ (1+1/200)^150 := by
    have r : (1:ℝ)+25*(1/200) ≤ (1+1/200)^25 := by norm_num
    rw [show 150=25*6 by decide,pow_mul]
    exact le_trans (by norm_num : (2:ℝ) ≤ (1+25*(1/200))^6)
      (pow_le_pow_left₀ (by norm_num) r _)
  have g : (t:ℝ) ≤ 2^(Nat.log 2 t+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  rw [power,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (g.trans (pow_le_pow_left₀ (by norm_num) h _)) _

theorem steps_length (big : 600001 ≤ t) : 2^biasSteps t ≤ t^19785000 := by
  have r : 2^(Nat.log 2 t+1) ≤ t^2 := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) (by omega)
  rw [biasSteps,Nat.mul_comm 150,pow_mul,pow_mul,show 19785000 = 2*150*65950 by decide,
    pow_mul t,pow_mul t]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left r _) _

theorem finish_length (big : 600001 ≤ t) (q : ℕ) :
    2^(biasSteps t+2)*(1+4*q) ≤ t^19785001*(q+1) := by
  rw [pow_add,mul_assoc,show 19785001 = 19785000+1 by decide,pow_succ t 19785000,mul_assoc]
  apply Nat.mul_le_mul (steps_length big)
  exact le_trans (by omega : 2^2*(1+4*q) ≤ 20*(q+1)) (Nat.mul_le_mul_right _ (by omega))

theorem length_twice {q m n k : ℕ} (a : m+4*q ≤ 2^k*(n+4*q)) :
    2*m+4*q+4*q ≤ 2^(k+1)*(n+4*q) := by
  rw [pow_succ',mul_assoc]
  omega

end Sketch
end BGT.Gap.Power.Rotations
