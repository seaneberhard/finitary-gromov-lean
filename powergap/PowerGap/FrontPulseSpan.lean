/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPulseData

/-! The chosen digit count and word length fit the whole cover. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


def reachLong (t : ℕ) (η : ℝ) : ℕ := 2^(t^22726000)*reachField η (tower t 22830000)

theorem pulse_span (big : 120000000 ≤ t) :
    3*(16^(t^10+1)*reachLong t a)*(t^101000000*2) ≤
      2^(t^22830000)*reachField a (tower t 22830000) := by
  have h : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have p₀ : 3 ≤ (2:ℕ)^(t^22726000) := by
    exact (by decide : 3 ≤ (2:ℕ)^2).trans
      (Nat.pow_le_pow_right (by decide) ((by omega : 2 ≤ t).trans
      (Nat.le_self_pow (by decide) t)))
  have p₁ : 16^(t^10+1) ≤ (2:ℕ)^(t^22726000) := by
    rw [show (16:ℕ)=2^4 by decide,← pow_mul]
    have y : 0 < t^10 := by positivity
    have e := Nat.mul_le_mul_right (t^10) (by omega : 8 ≤ t)
    rw [← pow_succ'] at e
    change 8*t^10 ≤ t^11 at e
    exact Nat.pow_le_pow_right (by decide) ((by omega : 4*(t^10+1) ≤ t^11).trans
      (Nat.pow_le_pow_right tp (by decide)))
  have p₂ : t^101000000*2 ≤ (2:ℕ)^(t^22726000) := by
    have d := (Nat.mul_le_mul_left (t^101000000) (by omega : 2 ≤ t)).trans_eq
      (pow_succ _ _).symm
    have l := poly_under big d ((by omega : 101000001 ≤ t).trans
      (Nat.le_self_pow (by decide) _)) (by decide : 3 ≤ 22726000)
    unfold tower at l
    exact_mod_cast l
  unfold reachLong
  refine (Nat.mul_le_mul (Nat.mul_le_mul p₀ (Nat.mul_le_mul_right _ p₁)) p₂).trans ?_
  have v := tower_raise h (by decide : 22726000 < 22830000) (by omega : 4 ≤ t)
  unfold tower at v
  have w : ((2:ℕ)^(t^22726000))^4 ≤ 2^(t^22830000) := by exact_mod_cast v
  apply le_trans _ (Nat.mul_le_mul_right _ w)
  exact le_of_eq (by ring)

end Front
end BGT.Gap.Power.Rotations
