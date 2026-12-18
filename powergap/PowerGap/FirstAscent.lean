/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RestartBudget

/-! The first ascent only has to reach the threshold for restarting. It ends well before the odds are large. -/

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

theorem odds_threshold (big : 600001 ≤ t) {x : ℝ}
    (gain : ((199/100)^rounds t 34682*invPower t 43300)*(1-x) ≤ x) :
    invPower t 8619 ≤ x := by
  have r : invPower t 8618 ≤ (199/100)^rounds t 34682*invPower t 43300 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (rounds_growth t 34682).le
      (invPower_pos big _).le)
    rw [invPower,invPower,show power t 43300 = power t 34682*power t 8618 from
      (power_mul t 34682 8618).symm,mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]
  by_contra! z
  have k : x < 1/2 := z.trans_le ((invPower_tiny big (by decide)).trans (by norm_num))
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-x by linarith only [k])
    (invPower_pos big 8618).le
  have b := (mul_le_mul_of_nonneg_right r (show 0 ≤ 1-x by linarith only [k])).trans gain
  linarith only [a,b,z,invPower_gain big (by decide : 8618 < 8619) (by norm_num : (2:ℝ) ≤ 600001)]

theorem first_ascent (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) :
    HigherStart t J ((relatives S R)^(6*orbitLength t q j)) := by
  let := Ready.nontrivial p
  have y := mean_initial (o.nonempty (Ready.has_one p)) (invPower_pos big _).le o.trace
  rw [sq,invPower_mul,show 21650+21650 = 43300 by decide] at y
  have l : invPower t 201 ≤ (invPower t 100)^2/32 := by
    rw [sq,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    exact invPower_gain big (by decide) (by norm_num)
  have g : 4*resolution t (j+1) ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 600001).trans (power_big big 300000 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big j)).trans (invPower_mono big (by decide))
  have a : 4000*invPower t 80000 ≤ invPower t 43300*invPower t 201 := by
    rw [invPower_mul]
    exact invPower_gain big (by decide) (by norm_num)
  have fee : (34682+7)*128 ≤ 35050*127 := by decide
  obtain ⟨f,r,n,cost,_,gain⟩ := score_path (n := rounds t 34682) p d o y
    (invPower_gain big (by decide) (by norm_num)) (invPower_pos big 100) le_rfl g o.cost
    (fun _ e => restart_cost big p.rank e fee) (invPower_pos big _).le l a
  exact new_start p d o r n cost (orbit_budget big p.rank le_rfl fee) (odds_threshold big gain)

end Sketch
end BGT.Gap.Power.Rotations
