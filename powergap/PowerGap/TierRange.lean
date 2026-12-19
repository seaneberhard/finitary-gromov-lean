/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierCost
public import PowerGap.TierTail
public import PowerGap.SteadyClose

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
set_option exponentiation.threshold 1200000
variable {t d j k l m a u : ℕ}

structure TierRange (l m k u : ℕ) : Prop where
  dim : 211498 ≤ k
  order : l ≤ 119120
  samples : m ≤ 300000
  cutoff : l < (u-1)+m
  two : u+l+27000 < m+m
  one : u+l+27000 < m+k
  basic : l+l+27000 < m+k
  empty : 208400+208400+(208400+208400)+530 < m+k+(k+k)
  saved : 208400+208400+530+2 ≤ m+k+27000

theorem tier_ledger (big : 600001 ≤ t) (rg : TierRange l m k u)
    (dim : t^k ≤ d) (count : j ≤ 2*t^l) :
    Ledger (t^u) (2/power t m) d j 0 (power t 27000)⁻¹ := by
  have p : 0 < t := by omega
  have slots : (j:ℝ) ≤ 2*power t l := by unfold power; exact_mod_cast count
  have g : power t k ≤ (d:ℝ) := Nat.cast_le.mpr dim
  have x : (0:ℝ)+j ≤ 8*power t l := by linarith only [slots,power_pos big l]
  refine ⟨one_le_pow₀ p,div_nonneg (by norm_num) (power_pos big _).le,
    (power_one big _).trans g,Nat.cast_nonneg _,?_,tier_pair big slots rg.two,
    tier_cross big slots g rg.one,tier_harmonic big le_rfl x g rg.basic⟩
  rw [← one_div]
  have b : (1000000:ℝ) ≤ power t 27000 := by
    have z := mul_le_mul (power_big big 1 le_rfl) (power_big big 26999 (by decide))
      (by norm_num) (power_pos big _).le
    rw [power_mul] at z
    exact (by norm_num : (1000000:ℝ) ≤ 600001*600001).trans z
  exact one_div_le_one_div_of_le (by norm_num) b

theorem tier_pay (big : 600001 ≤ t) {r : ℕ} (ex : r ≤ 4*t^208400)
    (rg : TierRange l m k u) (dim : t^k ≤ d) (count : j ≤ 2*t^l) :
    (2/power t m)*(r+j:ℝ)^2*(d:ℝ)⁻¹*
      ((10*(r:ℝ)*(d:ℝ)⁻¹)^2+51001*(power t 27000)⁻¹) ≤ 3*(power t 530)⁻¹ := by
  have p : 0 < t := by omega
  have g : power t k ≤ (d:ℝ) := Nat.cast_le.mpr dim
  have v := count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p
    (rg.order.trans (by decide : 119120 ≤ 208400))))
  have x : (r:ℝ)+j ≤ 8*power t 208400 := by
    unfold power
    exact_mod_cast (by omega : r+j ≤ 8*t^208400)
  have y := empty_cost big (Nat.cast_nonneg r) x (by unfold power; exact_mod_cast ex) g rg.empty
  have z := nonempty_cost big (Nat.cast_nonneg r) x g rg.saved
  rw [mul_add]
  exact (add_le_add y z).trans (by linarith only [inv_pos.mpr (power_pos big 530)])

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
