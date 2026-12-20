/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DimensionTransfer

/-! Round the square root of each target number of bits. This costs only a factor of four, uniformly over all product lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {t u v r i j l h d p : ℕ}

structure AtScale (t r i u : ℕ) : Prop where
  lower : t ≤ u
  left : t^(r+i) ≤ u^r
  right : u^r ≤ 2*t^(r+i)

theorem first_scale (t r : ℕ) : AtScale t r 0 t :=
  ⟨le_rfl,le_rfl,by rw [Nat.add_zero]; omega⟩

theorem find_scale (pos : 0 < r) (room : 2*r+1 ≤ t) (i : ℕ) :
    ∃ u, AtScale t r i u := by
  have high : t^r ≤ t^(r+i) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨u,a,b,c⟩ := Fractional.round pos room high
  exact ⟨u,a,b,c⟩

theorem AtScale.next (a : AtScale t r i u) (b : AtScale t r (i+1) v)
    (big : 4 ≤ t) : v^(2*r) ≤ u^(2*r+4) := by
  have step : v^r ≤ u^r*u^2 := by
    have g : 2*t ≤ u^2 := by
      rw [sq]
      exact Nat.mul_le_mul (by have := a.lower; omega) a.lower
    refine b.right.trans ?_
    rw [← add_assoc,pow_succ,mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul a.left (by rwa [mul_comm])
  have s := Nat.pow_le_pow_left step 2
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul,← pow_add,mul_comm r] at s
  exact s

theorem AtScale.length (a : AtScale t r i u) (big : 4 ≤ t)
    (ord : l ≤ r) (hi : i ≤ j) :
    u^l ≤ t^(l+j+1) := by
  have p : 0 < t := by omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p (r-l))
  have f : u^l * t^(r-l) ≤ u^r := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.lower _)).trans_eq ?_
    rw [← pow_add,Nat.add_sub_of_le ord]
  refine f.trans (a.right.trans ?_)
  rw [← pow_add]
  refine (Nat.mul_le_mul_right _ (show 2 ≤ t by omega)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right p (by omega)

def stageLength (t l j i : ℕ) : ℕ := 2^(i*t^(l+j+1))

theorem stage_start (t l j : ℕ) : stageLength t l j 0 = 1 := by
  simp [stageLength]

theorem stage_fits (big : 4 ≤ t) (many : j ≤ t) (room : l+j+2 ≤ h)
    (hi : i ≤ j) : stageLength t l j i ≤ 2^(t^h) := by
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_right _ (hi.trans many)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) room

theorem stage_advance (a : AtScale t r i u) (big : 4 ≤ t) (ord : l ≤ r)
    (hi : i ≤ j) :
    stageLength t l j i * 2^(u^l) ≤ stageLength t l j (i+1) := by
  unfold stageLength
  rw [← pow_add,Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (a.length big ord hi) _)

theorem AtScale.last (a : AtScale t r j u) (big : 4 ≤ t) (endpt : d < r+j) :
    (t^d)^2 < u^(2*r) := by
  rw [mul_comm 2,pow_mul]
  exact Nat.pow_lt_pow_left ((Nat.pow_lt_pow_right (by omega) endpt).trans_le a.left)
    (by decide)

end BGT.Gap.Power.Rotations
