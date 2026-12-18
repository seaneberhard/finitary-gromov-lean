/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RestartBudget

/-! A nonterminal ascent only has to reach the threshold for the next trace exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 600001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem odds_threshold (big : 600001 ≤ t) {x : ℝ} {w ℓ s : ℕ}
    (fit : s ≤ w+(ℓ+2))
    (gain : ((1999/1000)^rounds t w*invPower t s)*(1-x) ≤ x) :
    invPower t (ℓ+3) ≤ x := by
  have r : invPower t (ℓ+2) ≤ (1999/1000)^rounds t w*invPower t s := by
    refine le_trans ?_ (mul_le_mul (rounds_growth t w).le (invPower_mono big fit)
      (invPower_pos big _).le (by positivity))
    rw [invPower,invPower,← power_mul t w (ℓ+2),mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]
  by_contra! z
  have k : x < 1/2 := z.trans_le ((invPower_tiny big (by omega)).trans (by norm_num))
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-x by linarith only [k])
    (invPower_pos big (ℓ+2)).le
  have b := (mul_le_mul_of_nonneg_right r (show 0 ≤ 1-x by linarith only [k])).trans gain
  linarith only [a,b,z,invPower_gain big (by omega : ℓ+2 < ℓ+3) (by norm_num : (2:ℝ) ≤ 600001)]

theorem first_ascent (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c)
    (price : c.card ≤ 2^(2*(finrank ℝ E*t^214527))*b.card) {e ℓ : ℕ} (top : e ≤ 37332)
    (hi : ∀ V ∈ b, invPower t e ≤ tau (op V))
    (fit : ℓ+8 < 32975) (gain : e+e ≤ 21000+(ℓ+2)) :
    HigherStart t ℓ J ((relatives S R)^(6*orbitLength t q j)) := by
  let := Ready.nontrivial p
  have y := mean_initial (o.nonempty (Ready.has_one p)) (invPower_pos big _).le hi
  rw [sq,invPower_mul] at y
  have l : invPower t 201 ≤ (invPower t 100)^2/32 := by
    rw [sq,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    exact invPower_gain big (by decide) (by norm_num)
  have g : 4*resolution t (j+1) ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 600001).trans (power_big big 300000 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big j)).trans (invPower_mono big (by decide))

  have a : 40000*invPower t 84000 ≤ invPower t (e+e)*invPower t 201 := by
    rw [invPower_mul]
    exact invPower_gain big (by omega) (by norm_num)
  have fee : (21000+42)*800 ≤ 21100*799 := by decide
  obtain ⟨f,r,n,cost,_,z⟩ := score_path (n := rounds t 21000) p d o y
    (invPower_gain big (by omega) (by norm_num)) (invPower_pos big 100) le_rfl g price
    (fun _ x => restart_cost big p.rank x fee) (invPower_pos big _).le l a
  exact new_start fit p d o r n cost (orbit_budget big p.rank le_rfl fee)
    (odds_threshold big gain z)

end Sketch
end BGT.Gap.Power.Rotations
