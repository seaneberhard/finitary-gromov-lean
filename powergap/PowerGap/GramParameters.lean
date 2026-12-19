/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCeiling
public import PowerGap.GramSchedule

/-! A sufficient range of sample counts depending on order and dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

set_option exponentiation.threshold 1200000
variable {t d j k l m a : ℕ}

theorem harmonic_cost (big : 600001 ≤ t) {r : ℝ} (pr : 0 ≤ r)
    (slots : r+j ≤ 8*power t a) (dim : power t k ≤ (d:ℝ)) (fit : a+a+530 < m+k) :
    (2/power t m)*(r+j)^2*(d:ℝ)⁻¹ ≤ (power t 530)⁻¹ := by
  have p := (power_pos big _).trans_le dim
  rw [div_mul_eq_mul_div,← div_eq_mul_inv,div_div,← one_div,
    div_le_div_iff₀ (mul_pos (power_pos big _) p) (power_pos big _)]
  have g := coeff big (by norm_num : (128:ℝ) ≤ 600001) fit
  rw [← power_mul,← power_mul,← power_mul] at g
  have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) slots 2) (power_pos big 530).le
  have z := mul_le_mul_of_nonneg_left dim (power_pos big m).le
  linarith only [g,w,z]

structure Range (l m k : ℕ) : Prop where
  dim : 215398 ≤ k
  order : l ≤ 113920
  samples : m ≤ 300000
  cutoff : l < 14998+m
  two : 14999+l+530 < m+m
  one : 14999+l+530 < m+k
  saved : 199100+199100+530 < m+k

theorem ledger (big : 600001 ≤ t) {r : ℕ} (ex : r ≤ 4*t^199100) (rg : Range l m k)
    (dim : t^k ≤ d) (count : j ≤ 2*t^l) :
    Ledger (t^14999) (2/power t m) d j r (power t 530)⁻¹ := by
  have p : 0 < t := by omega
  have slots : (j:ℝ) ≤ 2*power t l := by unfold power; exact_mod_cast count
  have g : power t k ≤ (d:ℝ) := Nat.cast_le.mpr dim
  have u := count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p
    (rg.order.trans (by decide : 113920 ≤ 199100))))
  have x : (r:ℝ)+j ≤ 8*power t 199100 := by
    unfold power
    exact_mod_cast (by omega : r+j ≤ 8*t^199100)
  refine ⟨one_le_pow₀ p,div_nonneg (by norm_num) (power_pos big _).le,
    (power_one big _).trans g,Nat.cast_nonneg _,?_,pair_cost big slots rg.two,
    cross_cost_list big slots g rg.one,harmonic_cost big (Nat.cast_nonneg r) x g rg.saved⟩
  rw [← one_div]
  have b : (1000000:ℝ) ≤ power t 530 := by
    have z := mul_le_mul (power_big big 1 le_rfl) (power_big big 529 (by decide))
      (by norm_num) (power_pos big _).le
    rw [power_mul] at z
    exact (by norm_num : (1000000:ℝ) ≤ 600001*600001).trans z
  exact one_div_le_one_div_of_le (by norm_num) b

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
