/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreIteration

/-! The conjugacy orbit at the plateau contradicts the growth of the conditional mean. No further restriction to a weak block is needed. -/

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

theorem orbit_budget (big : 600001 ≤ t) {d : ℕ} (base : t^284998 ≤ d)
    (small : n ≤ rounds t 45151) :
    charges t (2*(d*t^239066)) n+1 ≤ d*t^284996 := by
  have p : 0 < t := by omega
  have dp : 0 < d := lt_of_lt_of_le (pow_pos p _) base
  have k : 2*(d*t^239066)+t^4 ≤ d*t^239067 := by
    have y := (Nat.pow_le_pow_right p (by decide : 4 ≤ 239066)).trans
      (Nat.le_mul_of_pos_left _ dp)
    rw [pow_succ' t 239066,mul_left_comm d t]
    exact le_trans (by omega : 2*(d*t^239066)+t^4 ≤ 3*(d*t^239066))
      (Nat.mul_le_mul_right _ (by omega))
  have m := (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans
    (rounds_length big (by decide : (45151+7)*128 ≤ 45600*127))
  refine (Nat.add_le_add_left (pow_pos p 4) _).trans ?_
  rw [charges_id]
  refine (Nat.mul_le_mul m k).trans ?_
  rw [mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide))

theorem exclude_orbit (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) : False := by
  let := Ready.nontrivial p
  have y := mean_initial (o.nonempty (Ready.has_one p)) (invPower_pos big _).le o.trace
  rw [sq,invPower_mul,show 15025+15025 = 30050 by decide] at y
  have z : 2*(invPower t 7550)^2 ≤ invPower t 15010 := by
    rw [sq,invPower_mul]
    exact invPower_gain big (by decide) (by norm_num)
  have l : invPower t 15101 ≤ (invPower t 7550)^2/32 := by
    rw [sq,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    exact invPower_gain big (by decide) (by norm_num)
  have g : 4*resolution t (j+1) ≤ invPower t 7550 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 600001).trans (power_big big 300000 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big j)).trans (invPower_mono big (by decide))
  have a : 4000*invPower t 80000 ≤ invPower t 30050*invPower t 15101 := by
    rw [invPower_mul]
    exact invPower_gain big (by decide) (by norm_num)
  have f := score_limit p d o y (invPower_gain big (by decide) (by norm_num))
    (invPower_pos big 7550) z g o.cost (fun _ e => orbit_budget big p.rank e)
    (invPower_pos big _).le l a
  rw [invPower_mul,show 30050+15101=45151 by decide,invPower,← div_eq_mul_inv,
    div_le_iff₀ (power_pos big _),one_mul] at f
  exact (rounds_growth t 45151).not_ge f

theorem no_design (t : ℕ) : ¬ DesignBlock t := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_,_,_,d⟩
  obtain ⟨j,b,c,h⟩ := d.large_orbit p
  exact exclude_orbit p d h

theorem rotation_from_orbits : RotationSaving :=
  from_design (Eventually.of_forall no_design)

end Sketch
end BGT.Gap.Power.Rotations
