/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierCost
public import PowerGap.TierTail
public import PowerGap.DiagonalClose
public import PowerGap.DiagonalDust

/-! Admissible costs for the sampling calculation at a variable test depth. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

structure TierRange (l m k u a : ℕ) : Prop where
  grade : 1897949 ≤ a
  dim : 1899996 ≤ k
  order : l ≤ 1164730
  samples : m ≤ 3000001
  cutoff : l < (u-1)+m
  two : l+1500 < m+m
  one : l+1500 < m+k
  basic : l+l+1500 < m+k
  empty : a+a+(a+a)+530 < m+k+(k+k)

theorem tier_ledger (big : 6000001 ≤ t) (rg : TierRange l m k u a)
    (dim : t^k ≤ d) (count : j ≤ 2*t^l) :
    Ledger (t^u) (2/power t m) d j 0 (power t 1500)⁻¹ := by
  have p : 0 < t := by omega
  have slots : (j:ℝ) ≤ 2*power t l := by unfold power; exact_mod_cast count
  have g : power t k ≤ (d:ℝ) := Nat.cast_le.mpr dim
  have x : (0:ℝ)+j ≤ 8*power t l := by linarith only [slots,power_pos big l]
  refine ⟨one_le_pow₀ p,div_nonneg (by norm_num) (power_pos big _).le,
    (power_one big _).trans g,Nat.cast_nonneg _,?_,tier_pair big slots rg.two,
    tier_cross big slots g rg.one,tier_harmonic big le_rfl x g rg.basic⟩
  rw [← one_div]
  have b : (1000000:ℝ) ≤ power t 1500 := by
    have z := mul_le_mul (power_big big 1 le_rfl) (power_big big 1499 (by decide))
      (by norm_num) (power_pos big _).le
    rw [power_mul] at z
    exact (by norm_num : (1000000:ℝ) ≤ 6000001*6000001).trans z
  exact one_div_le_one_div_of_le (by norm_num) b

theorem tier_pay (big : 6000001 ≤ t) {r : ℕ} (ex : r ≤ 4*t^a)
    (rg : TierRange l m k u a) (dim : t^k ≤ d) (count : j ≤ 2*t^l) :
    (2/power t m)*(r+j:ℝ)^2*(d:ℝ)⁻¹*
      (10*(r:ℝ)*(d:ℝ)⁻¹)^2 ≤ (power t 530)⁻¹ := by
  have p : 0 < t := by omega
  have g : power t k ≤ (d:ℝ) := Nat.cast_le.mpr dim
  have v := count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p
    (rg.order.trans (by have := rg.grade; omega : 1164730 ≤ a))))
  have x : (r:ℝ)+j ≤ 8*power t a := by
    unfold power
    exact_mod_cast (by omega : r+j ≤ 8*t^a)
  exact empty_cost big (Nat.cast_nonneg r) x (by unfold power; exact_mod_cast ex) g rg.empty

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
