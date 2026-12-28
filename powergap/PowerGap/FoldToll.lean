/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldChunk

/-! The finer cover needed for the simultaneous selection of blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
namespace ShortProbes
open Sketch

variable {n d h i m B t j k H J : ℕ}
set_option exponentiation.threshold 25000000

theorem band_j (big : 6000001 ≤ t) (hi : n ≤ 2^t) (h : ℕ) :
    4*n^(12*(100*2^h)) ≤ 2^(t^3*2^h) := by
  have a : 1 ≤ (2:ℕ)^h := Nat.one_le_pow _ _ (by decide)
  have b : 1200*t+2 ≤ t^3 := by
    have p : t*1202 ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    have q : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  calc
    _ ≤ 2^2*(2^t)^(12*(100*2^h)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = 2^(2+t*(12*(100*2^h))) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply le_trans _ (Nat.mul_le_mul_right (2^h) b)
      nlinarith only [a]

theorem band_payment (big : 6000001 ≤ t) (jp : 1 ≤ J) (h H : ℕ) :
    100*2^h*penalty H J ≤ 100*t^10*penalty H (2^h*J) := by
  let b := separationIndex H
  let c := (b+2)*(2*(b+1))
  have a : b+1 ≤ c*J := by
    have u : b+1 ≤ c := by
      unfold c
      exact (show b+1 ≤ 2*(b+1) by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact u.trans (Nat.le_mul_of_pos_right _ jp)
  have r : 2 ≤ t^10 := (show 2 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  calc
    _ = 100*2^h*(b+1+c*J) := by unfold penalty c b; ring
    _ ≤ 100*2^h*(c*J+c*J) := Nat.mul_le_mul_left _ (Nat.add_le_add_right a _)
    _ = 100*2*(c*(2^h*J)) := by ring
    _ ≤ 100*t^10*(b+1+c*(2^h*J)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ r) (Nat.le_add_left _ _)
    _ = _ := by unfold penalty c b; ring

theorem band_length {l : ℕ} (big : 6000001 ≤ t) (hi : n ≤ 2^t)
    (words : m^H ≤ n^6) (steps : 2*(separationIndex H+1) ≤ t) (jp : 1 ≤ J) (h : ℕ) :
    ((l+l)+(l+l))*m^H*(1+4^(2*(separationIndex H+1)))^J ≤
      (l+l)*2^(t^16*(2^h*J)) := by
  have p : 0 < (2:ℕ)^(t^8) := by positivity
  have b : (l+l)+(l+l) ≤ (l+l)*((2^(t^8)+2^(t^8))+(2^(t^8)+2^(t^8))) := by
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have a := price_length big hi words steps jp
  have s : 2^(t^16*J) ≤ 2^(t^16*(2^h*J)) := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)) ?_
  rw [mul_assoc (l+l), mul_assoc (l+l)]
  exact Nat.mul_le_mul_left _ (a.trans s)

end ShortProbes
end BGT.Gap.Power.Rotations
