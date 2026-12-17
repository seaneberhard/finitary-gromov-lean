/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Selection

/-! Explicit geometric tolerances for the block selection. The number of possible drops is bounded by n/r, and each costs a single geometric factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {n h r w i j : ℕ} {D z : ℝ}

def cut (j : ℕ) (z : ℝ) (i : ℕ) := z^(i+1) / z^(2*j+2)
def gap (j : ℕ) (z : ℝ) (i : ℕ) := 3*z^i / z^(2*j+2)
def widthAt (n : ℕ) (D : ℝ) (i : ℕ) := (D-i/(n:ℝ))/10000

theorem index_bound (steps : n ≤ j*r) (hi : i*r < n) : i < j :=
  lt_of_not_ge fun bad => hi.not_ge (steps.trans (Nat.mul_le_mul_right _ bad))

theorem frac_bound (rp : 0 < r) (hi : i*r < n) : (i:ℝ)/n < 1 := by
  have e := (Nat.le_mul_of_pos_right _ rp).trans_lt hi
  rw [div_lt_one (by exact_mod_cast (show 0 < n by omega))]
  exact_mod_cast e

theorem cut_upper (big : 1 ≤ z) (ij : i < j) : cut j z i ≤ (z^(j+2))⁻¹ := by
  have p : 0 < z := by linarith
  rw [cut,le_inv_comm₀ (by positivity) (by positivity),inv_div]
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ big (by omega)

theorem cut_small (np : 0 < n) (huge : 80000*(n:ℝ) ≤ z) (ij : i < j) :
    cut j z i ≤ (80000*(n:ℝ))⁻¹ := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have b : 1 ≤ z := by linarith
  refine (cut_upper b ij).trans ?_
  rw [← one_div,← one_div (80000 * (n:ℝ))]
  exact one_div_le_one_div_of_le (by positivity)
    (huge.trans (le_self_pow₀ b (by omega)))

theorem gap_exact (p : 0 < z) (j i : ℕ) : gap j z i = 3/z * cut j z i := by
  unfold gap cut
  rw [pow_succ]
  field_simp
  rw [pow_succ]

def geometric (np : 0 < n) (hp : 0 < h) (rp : 0 < r)
    (room : 64*n^3*w ≤ r*h^2) (steps : n ≤ j*r)
    (huge : 80000*(n:ℝ) ≤ z) (dp : 2 ≤ D) :
    Schedule n h r w where
  ρ := widthAt n D
  δ := gap j z
  τ := cut j z
  np := np
  hp := hp
  rp := rp
  room := room
  initial := by
    have : 0 < z := lt_of_lt_of_le (by positivity) huge
    unfold gap
    positivity
  large := by
    intro i hi
    unfold widthAt
    linarith only [frac_bound rp hi,dp]
  range := by
    intro i hi
    have zn : 0 < z := lt_of_lt_of_le (by positivity) huge
    refine ⟨by unfold cut; positivity,(cut_small np huge (index_bound steps hi)).trans_lt ?_⟩
    have a : 1 ≤ (n:ℝ) := by exact_mod_cast np
    exact inv_lt_one_of_one_lt₀ (by linarith)
  diameter := by
    intro i hi
    have a : i*r < n := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hi
    have e := cut_small np huge (index_bound steps a)
    have eq : (80000*(n:ℝ))⁻¹ = (1/(n:ℝ))/80000 := by
      rw [mul_inv,one_div,div_eq_mul_inv,mul_comm]
    rw [eq] at e
    unfold widthAt
    rw [Nat.cast_succ,add_div]
    linarith only [e]
  error := by
    intro i _
    have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast np
    have zp : 0 < z := by linarith
    have e : gap j z i ≤ cut j z i := by
      rw [gap_exact zp]
      exact mul_le_of_le_one_left (by unfold cut; positivity)
        ((div_le_one zp).mpr (by linarith))
    have a : gap j z (i+1) = 3*cut j z i := by
      unfold gap cut
      rw [mul_div_assoc]
    linarith only [a,e]

end BGT.Gap.Power.Rotations
