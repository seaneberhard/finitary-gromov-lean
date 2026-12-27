/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridDim

/-! Integer margins in the sampling cost and the final four-coordinate charge. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem grid_numbers (dp : 0 < d) :
    0 < gridCount d ∧ (d:ℝ) ≤ gridCount d * (1/10^52:ℝ) ∧
      (gridCount d:ℝ) ≤ (gridCount d:ℝ)^2*(1/10^24:ℝ) ∧
      (d:ℝ) ≤ (gridCount d:ℝ)^2*(27*(1/10^24:ℝ)) := by
  have p : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have k : (d:ℝ) ≤ (d:ℝ)^2 := le_self_pow₀ p (by decide)
  unfold gridCount
  push_cast
  exact ⟨by positivity,by linarith only [],by linarith only [k,p],by linarith only [k,p]⟩

theorem grid_savings (big : 120000000 ≤ t) (e : ℕ)
    (h : (2*probeBits (2^e))^(2*10^49) ≤ t) (A i : ℕ) :
    (2*probeBits (2^e))^(2*10^49)*t^(A+4*i) ≤ t^(A+4*i+2) := by
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem grid_bits (big : 120000000 ≤ t) (floor : 53000000 ≤ A) :
    t^(A+4*0+2)+t^22680000*4 ≤ t^(A+3) := by
  have tp : 0 < t := by omega
  have a := Nat.pow_le_pow_right tp (by omega : 22680000 ≤ A+2)
  have h := Nat.mul_le_mul_left (t^(A+2)) (by omega : 5 ≤ t)
  rw [← pow_succ,show A+2+1=A+3 from rfl] at h
  rw [mul_zero,add_zero]
  omega

end Front
end BGT.Gap.Power.Rotations
