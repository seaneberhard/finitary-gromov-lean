/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Budgets
public import PowerGap.PilotPrelude
public import PowerGap.RankPacking
public import PowerGap.StrongStages

/-! The auxiliary packing argument uses the projection estimate in every
dimension. Its word horizon is shorter than in the recursive argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd.LastPass
set_option exponentiation.threshold 25000000
variable {t a b c : ℕ}

theorem projected_power_room (big : 6000001 ≤ t) (space : 300001+b+1 ≤ c+a) :
    2*(t^300001)*t^b ≤ t^c*t^a := by
  calc
    _ ≤ t*(t^300001)*t^b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = t^(300001+b+1) := by
      rw [← pow_succ',← pow_add,show 300001+1+b = 300001+b+1 by omega]
    _ ≤ t^(c+a) := Nat.pow_le_pow_right (by omega) space
    _ = _ := pow_add _ _ _

theorem projected_huge_ratio (big : 6000001 ≤ t) (k : ℕ) (kp : 2 ≤ k) :
    80000*(((t^300001:ℕ)):ℝ) ≤ 2^(t^k) := by
  have tp : 0 < t := by omega
  have e : 80000*t^300001 ≤ (2:ℕ)^(t^k) := by
    calc
      _ ≤ t*t^300001 := Nat.mul_le_mul_right _ (by omega)
      _ = t^300002 := (pow_succ' _ _).symm
      _ ≤ (2^t)^300002 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _
      _ ≤ 2^(t^k) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide)
          ((Nat.mul_le_mul_left _ (by omega : 300002 ≤ t)).trans
            ((sq t).symm.le.trans (Nat.pow_le_pow_right tp kp)))
  exact_mod_cast e

theorem projected_dim {n : ℕ} (big : 6000001 ≤ t) (dim : n ≤ t^300001)
    (k : ℕ) (l : 2 ≤ k) : (n:ℝ) ≤ tower t k := by
  exact strong_dim big (dim.trans (Nat.pow_le_pow_right (by omega) (by decide))) k l

end BGT.Gap.Power.Rotations.TightEnd.LastPass
