/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalCount
public import PowerGap.ProbeBudget

/-! Explicit margins for compressing an almost commuting family at inverse polynomial precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {t i k b : ℕ}

theorem local_size (big : 6000001 ≤ n) (size : n^(k+3) ≤ 2^l) :
    1+invPower n (k+2) ≤ 2^l*invPower n (k+2) := by
  have p := power_pos big (k+2)
  have le : 2*power n (k+2) ≤ 2^l :=
    (power_gain big (by omega : k+2 < k+3) (by norm_num)).trans (by
      unfold power
      exact_mod_cast size)
  apply (le_trans (show 1+invPower n (k+2) ≤ 2 by linarith only [invPower_one big (k+2)]))
  rw [invPower,← div_eq_mul_inv,le_div_iff₀ p]
  exact le

theorem local_price_fit (big : 6000001 ≤ n) (k : ℕ) :
    (n:ℝ)^2*((invPower n (2*k+6))⁻¹*(8*invPower n (4*k+30))) ≤
      invPower n (2*k+20) := by
  have z : (invPower n (2*k+6))⁻¹ = power n (2*k+6) := inv_inv _
  have d : (n:ℝ)^2 = power n 2 := by simp [power]
  rw [z,d,← mul_assoc,power_mul,mul_left_comm,← mul_assoc]
  exact power_inv_gain big (by omega) (by norm_num)

theorem local_price_room (big : 6000001 ≤ n) (k : ℕ) :
    (4*invPower n (k+2))^2+2*((n:ℝ)*invPower n (2*k+6)) ≤ (invPower n (k+1))^2 := by
  have e : (n:ℝ) = power n 1 := by simp [power]
  rw [mul_pow,invPower_pow,invPower_pow,e]
  linarith only [invPower_gain big (by omega : (k+1)*2 < (k+2)*2)
    (by norm_num : (32:ℝ) ≤ 6000001),power_inv_gain big
      (by omega : 1+(k+1)*2 < 2*k+6) (by norm_num : (4:ℝ) ≤ 6000001)]

theorem local_price_reserve (big : 6000001 ≤ n) (k : ℕ) :
    invPower n (4*k+31)+6*(n:ℝ)*(invPower n (2*k+20))^2 ≤ invPower n (4*k+30) ∧
    invPower n (k+1)+8*(n:ℝ)*invPower n (2*k+20) ≤ invPower n k := by
  have e : (n:ℝ) = power n 1 := by simp [power]
  rw [invPower_pow,e]
  constructor
  · linarith only [invPower_gain big (by omega : 4*k+30 < 4*k+31)
      (by norm_num : (2:ℝ) ≤ 6000001),power_inv_gain big
        (by omega : 1+(4*k+30) < (2*k+20)*2) (by norm_num : (12:ℝ) ≤ 6000001)]
  linarith only [invPower_gain big (by omega : k < k+1)
    (by norm_num : (2:ℝ) ≤ 6000001),power_inv_gain big
      (by omega : 1+k < 2*k+20) (by norm_num : (16:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations
