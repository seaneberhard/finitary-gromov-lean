/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBallMargin

/-! The word budget for the fixed-radius commutation estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


def reachNear (t : ℕ) (η : ℝ) := 2^(t^22724000)*reachField η (tower t 22830000)

theorem near_span (big : 120000000 ≤ t) (η : ℝ) :
    let n := reachNear t η
    reachField η (tower t 22830000) ≤ n ∧
      2*(conjugateCost t (6*n) η+4*n)+2*n ≤ reachLong t η := by
  have h : 6000001 ≤ t := by omega
  let q := reachField η (tower t 22830000)
  let b : ℕ := 2^(t^22724000)
  have l : 30*t^16 ≤ b := by
    have j : 30*t^16 ≤ t^17 := by rw [pow_succ' t 16];exact Nat.mul_le_mul_right _ (by omega)
    have v := poly_under big j ((by omega : 17 ≤ t).trans (Nat.le_self_pow (by decide) _))
      (by decide : 3 ≤ 22724000)
    unfold tower at v
    unfold b
    exact_mod_cast v
  have s : b^2 ≤ 2^(t^22726000) := by
    have v := tower_raise h (by decide : 22724000 < 22726000) (by omega : 2 ≤ t)
    unfold tower at v
    unfold b
    exact_mod_cast v
  have e : q ≤ b*q := Nat.le_mul_of_pos_left _ (by unfold b;positivity)
  have i : b*q ≤ t^16*(b*q) :=
    Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have u : t^16*(6*(b*q)+2*q) ≤ 8*(t^16*(b*q)) := by
    rw [mul_left_comm 8]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨e,?_⟩
  change 2*(t^16*(6*(b*q)+2*q)+2*q+4*(b*q))+2*(b*q) ≤ 2^(t^22726000)*q
  refine le_trans (by omega : _ ≤ 30*(t^16*(b*q))) ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ l).trans ((mul_assoc b b q).symm.le.trans
    (Nat.mul_le_mul_right _ (by rw [← sq];exact s)))

end Front
end BGT.Gap.Power.Rotations
