/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RestartBudget

/-! The terminal ascent forces a contradiction with the variance estimate. -/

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

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem exclude_orbit (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c)
    (price : c.card ≤ 2^(2*(finrank ℝ E*t^1617999))*b.card) {e : ℕ}
    (hi : ∀ V ∈ b, invPower t e ≤ tau (op V)) (small : e+e+201 ≤ 1100) : False := by
  let := Ready.nontrivial p
  have y := mean_initial (o.nonempty (Ready.has_one p)) (invPower_pos big _).le hi
  rw [sq,invPower_mul] at y
  have l : invPower t 201 ≤ (invPower t 100)^2/32 := by
    rw [sq,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    exact invPower_gain big (by decide) (by norm_num)
  have g : 4*fixedFine t ≤ invPower t 100 :=
    ((mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 6000001).trans (power_big big 3000001 (by decide)))
      (dyadic_pos _ _).le).trans (resolution_cost big (t^32))).trans (invPower_mono big (by decide))

  have a : 320000*invPower t 2000 ≤ invPower t (e+e)*invPower t 201 := by
    rw [invPower_mul]
    exact invPower_gain big (by omega) (by norm_num)
  have fee : (e+e+201+42)*8000 ≤ 1200*7999 :=
    (Nat.mul_le_mul_right 8000 (Nat.add_le_add small (le_refl 42))).trans (by decide)
  have f := score_limit (n := rounds t (e+e+201)) p d o y (invPower_gain big (by omega) (by norm_num))
    (invPower_pos big 100) le_rfl g price (fun _ z => restart_cost big p.rank z fee)
    (invPower_pos big _).le l a
  rw [invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),one_mul] at f
  exact (rounds_growth t (e+e+201)).not_ge f

end Sketch
end BGT.Gap.Power.Rotations
