/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalNumbers

/-! Word counts and energy margins for the two families of tests. -/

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

theorem probe_many_power (big : 6000001 ≤ n) (d : a ≤ n) (non : 0 ≤ a) (k : ℕ) :
    4*a^2 < (↑(n^(2*k+10):ℕ):ℝ)*(invPower n k)^2 := by
  have e : (n:ℝ)^2 = power n 2 := by simp [power]
  have x : a^2 ≤ power n 2 := by rw [← e]; exact pow_le_pow_left₀ non d _
  change 4*a^2 < power n (2*k+10)*(invPower n k)^2
  rw [invPower_pow,invPower,← div_eq_mul_inv,lt_div_iff₀ (power_pos big _),mul_assoc]
  have h := mul_le_mul_of_nonneg_right x (power_pos big (k*2)).le
  rw [power_mul] at h
  linarith only [h,power_gain big (by omega : 2+k*2 < 2*k+10)
    (by norm_num : (5:ℝ) ≤ 6000001),power_pos big (2+k*2)]

theorem probe_energy_power (big : 6000001 ≤ n) (d : a ≤ n) (non : 0 ≤ a) (low : j ≤ n)
    (gain : (3/4:ℝ)^j ≤ invPower n 2020) :
    (3/4:ℝ)^j*(a^2*2^2) +
      a^2*((↑(n^2010:ℕ):ℝ)*invPower n 3060+j*invPower n 3060)^2 ≤ (invPower n 990)^2 := by
  have e : (n:ℝ)^2 = power n 2 := by simp [power]
  have x : a^2 ≤ power n 2 := by rw [← e]; exact pow_le_pow_left₀ non d _
  have y : (j:ℝ) ≤ power n 2010 := by
    have f : (n:ℝ) = power n 1 := by simp [power]
    exact (Nat.cast_le.mpr low).trans (f.le.trans (power_mono big (by decide : 1 ≤ 2010)))
  have z := (mul_le_mul_of_nonneg_right y (invPower_pos big 3060).le)
  have p : power n 2010*invPower n 3060+j*invPower n 3060 ≤ invPower n 1040 := by
    linarith only [z,power_inv_gain big (by decide : 2010+1040 < 3060)
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have v := mul_le_mul gain (mul_le_mul_of_nonneg_right x (sq_nonneg (2:ℝ)))
    (by positivity) (invPower_pos big _).le
  have hn := invPower_pos big 3060
  have hn₁ := power_pos big 2010
  have w := mul_le_mul x (pow_le_pow_left₀ (by positivity) p 2)
    (sq_nonneg _) (power_pos big _).le
  rw [invPower_pow] at w ⊢
  change (3/4:ℝ)^j*(a^2*2^2)+a^2*(power n 2010*invPower n 3060+j*invPower n 3060)^2 ≤ _
  linarith only [v,w,power_inv_gain big (by decide : 2+990*2 < 2020)
    (by norm_num : (8:ℝ) ≤ 6000001),power_inv_gain big (by decide : 2+990*2 < 1040*2)
    (by norm_num : (2:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations
