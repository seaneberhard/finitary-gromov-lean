/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeakObstruction

/-! The weak schedule leaves room for sharply tilted tests and for lifting their supporting words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t k m j q : ℕ} {big : 6000001 ≤ t}

def slack (big : 6000001 ≤ t) (k h : ℕ) := (weak big).δ k * tower t h

theorem weak_delta (big : 6000001 ≤ t) (k : ℕ) : 0 < (weak big).δ k := by
  change 0 < gap _ (tower t 180) k
  have p := tower_pos t 180
  unfold gap
  positivity

theorem slack_pos (big : 6000001 ≤ t) (k h : ℕ) : 0 < slack big k h :=
  mul_pos (weak_delta _ _) (tower_pos _ _)

theorem slack_mono (big : 6000001 ≤ t) (k : ℕ) {i j : ℕ} (lt : i ≤ j) :
    slack big k i ≤ slack big k j :=
  mul_le_mul_of_nonneg_left (tower_mono big lt) (weak_delta big k).le

theorem slack_grows (big : 6000001 ≤ t) (k : ℕ) {i j : ℕ} (lt : i < j)
    {c : ℝ} (p : c ≤ tower t i) : c * slack big k i ≤ slack big k j := by
  rw [slack,slack,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weak_delta _ _).le
  exact (mul_le_mul_of_nonneg_right p (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big lt (by omega)))

theorem slack_bound (big : 6000001 ≤ t) (k : ℕ) {i : ℕ} (lt : i < 180) :
    slack big k i ≤ (weak big).τ k := by
  let z := tower t 180
  have zp : 0 < z := tower_pos _ _
  have a : 3*tower t i ≤ z := by
    have b : 3 ≤ tower t 179 := le_trans (by norm_num) (tower_big big _ (by decide))
    exact (mul_le_mul b (tower_mono big (show i ≤ 179 by omega))
      (tower_pos _ _).le (tower_pos _ _).le).trans
        ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  change gap _ z k*tower t i ≤ cut _ z k
  rw [gap_exact zp,mul_right_comm]
  apply mul_le_of_le_one_left (by unfold cut; positivity)
  rw [div_mul_eq_mul_div,div_le_one zp]
  exact a

theorem weak_box (big : 6000001 ≤ t) (k : ℕ) :
    2+(weak big).δ k ≤ tower t 19515*(weak big).δ k := by
  have p := weak_delta big k
  have v : t^19332+2 ≤ t^19333 := by
    have w : 1 ≤ t^19332 := one_le_pow₀ (by omega)
    rw [pow_succ']
    nlinarith
  have e := tensor_power (a := 180) (c := 19515) big v (by decide)
  have z : 3 ≤ tower t 19515*(weak big).δ k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e p.le)
    change 3 ≤ (tower t 180)^(t^19332+2) * gap _ (tower t 180) k
    unfold gap
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (tower_pos _ _).ne')]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (tower_one _ _))
  have w := mul_le_mul_of_nonneg_right (tower_big big 19515 (by decide)) p.le
  linarith only [z,w]

theorem weak_tiny (big : 6000001 ≤ t) (k : ℕ) (v : k*t^280668 < t^300000)
    {i : ℕ} (lt : i < 180) : slack big k i ≤ 1 :=
  (slack_bound big k lt).trans ((weak big).range _ v).2.le

end Sketch
end BGT.Gap.Power.Rotations
