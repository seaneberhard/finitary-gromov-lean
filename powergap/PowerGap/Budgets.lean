/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Spacing

/-! Strong and weak schedules with separate losses and thresholds, expressed as integer powers of t. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {t a b c j : ℕ}

theorem power_room (big : 6000001 ≤ t) (space : 300000+b+1 ≤ c+a) :
    2*(t^300000)*t^b ≤ t^c*t^a := by
  calc
    _ ≤ t*(t^300000)*t^b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = t^(300000+b+1) := by
      rw [← pow_succ',← pow_add,show 300000+1+b = 300000+b+1 by omega]
    _ ≤ t^(c+a) := Nat.pow_le_pow_right (by omega) space
    _ = _ := pow_add _ _ _

theorem huge_ratio (big : 6000001 ≤ t) (k : ℕ) (kp : 2 ≤ k) :
    80000*(((t^300000:ℕ)):ℝ) ≤ 2^(t^k) := by
  have tp : 0 < t := by omega
  have e : 80000*t^300000 ≤ (2:ℕ)^(t^k) := by
    calc
      _ ≤ t*t^300000 := Nat.mul_le_mul_right _ (by omega)
      _ = t^300001 := (pow_succ' _ _).symm
      _ ≤ (2^t)^300001 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _
      _ ≤ 2^(t^k) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide)
          ((Nat.mul_le_mul_left _ (by omega : 300001 ≤ t)).trans
            ((sq t).symm.le.trans (Nat.pow_le_pow_right tp kp)))
  exact_mod_cast e

theorem rank_power_room (big : 6000001 ≤ t) (space : 3000001+b+1 ≤ c+a) :
    2*(t^3000001)*t^b ≤ t^c*t^a := by
  calc
    _ ≤ t*(t^3000001)*t^b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = t^(3000001+b+1) := by
      rw [← pow_succ',← pow_add,show 3000001+1+b = 3000001+b+1 by omega]
    _ ≤ t^(c+a) := Nat.pow_le_pow_right (by omega) space
    _ = _ := pow_add _ _ _

theorem rank_huge_ratio (big : 6000001 ≤ t) (k : ℕ) (kp : 2 ≤ k) :
    80000*(((t^3000001:ℕ)):ℝ) ≤ 2^(t^k) := by
  have tp : 0 < t := by omega
  have e : 80000*t^3000001 ≤ (2:ℕ)^(t^k) := by
    calc
      _ ≤ t*t^3000001 := Nat.mul_le_mul_right _ (by omega)
      _ = t^3000002 := (pow_succ' _ _).symm
      _ ≤ (2^t)^3000002 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _
      _ ≤ 2^(t^k) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide)
          ((Nat.mul_le_mul_left _ (by omega : 3000002 ≤ t)).trans
            ((sq t).symm.le.trans (Nat.pow_le_pow_right tp kp)))
  exact_mod_cast e

def weak (big : 6000001 ≤ t) :
    Schedule (t^300000) (t^593599) (t^280668) (t^567860) :=
  geometric (j := t^19332) (z := 2^(t^180)) (D := 3)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (power_room big (by decide)) (by rw [← pow_add])
    (huge_ratio big _ (by decide)) (by norm_num)

theorem massive {s : ℕ} (big : 6000001 ≤ t)
    (h : 2^((t^a)^2) ≤ s^(64*(t^300000)^2)) (room : b+1+600000 ≤ a*2) :
    2^(t^b) ≤ s := by
  have tp : 0 < t := by omega
  by_contra! fail
  have x := Nat.pow_lt_pow_left fail (by positivity : 64*(t^300000)^2 ≠ 0)
  apply x.not_ge
  rw [← pow_mul]
  apply le_trans _ h
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ t^b*(t*(t^300000)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = t^(b+1+600000) := by rw [← pow_mul,← mul_assoc,← pow_succ,← pow_add]
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right tp room

theorem large_space {d : ℕ} (big : 6000001 ≤ t)
    (h : t^a ≤ 32*t^300000*d) (room : 300001+b ≤ a) : t^b ≤ d := by
  have tp : 0 < t := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*t^300000)
  refine le_trans ?_ h
  calc
    _ ≤ t*t^300000*t^b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = t^(300001+b) := by rw [← pow_succ',← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right tp room

theorem finer {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)) {ρ σ : ℝ} (le : σ ≤ ρ) :
    price s U ρ ≤ price s U σ := by
  obtain ⟨f,count,cell⟩ := realization s (fun x => op (U x)) σ
  exact cells.bound ⟨f,count,fun _ hi _ hj ne eq => (cell _ hi _ hj ne eq).trans le⟩

end BGT.Gap.Power.Rotations
