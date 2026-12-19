/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProjectionStep

/-! Choose the auxiliary averaging law at a precision coarser than the tensor test. Its words will therefore preserve that test at the required absolute precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

variable {t i n h q : ℕ} {big : 600001 ≤ t} {ε : ℝ}
theorem turn_positive (big : 600001 ≤ t) (i h : ℕ) : 0 < scalarTrack t i h :=
  (stage_δ big i).trans_le (track_base big i h)

theorem turn_box (big : 600001 ≤ t) (i h : ℕ) :
    2+scalarTrack t i h ≤ tower t 215190*scalarTrack t i h := by
  have p := turn_positive big i h
  have v : t^100900+2 ≤ t^100901 := by
    have w : 1 ≤ t^100900 := one_le_pow₀ (by omega)
    rw [pow_succ']
    nlinarith
  have e : (tower t 114240)^(t^100900+2) ≤ tower t 215190 := by
    rw [tower,tower,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ v).trans
      ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))))
  have k : 3 ≤ tower t 215190*scalarTrack t i h := by
    refine le_trans ?_ (mul_le_mul e (track_base big i h) (stage_δ big i).le (tower_pos _ _).le)
    change 3 ≤ (tower t 114240)^(t^100900+2) * gap _ (tower t 114240) i
    unfold gap
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (tower_pos _ _).ne')]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (tower_one _ _))
  have w := mul_le_mul_of_nonneg_right (tower_big big 215190 (by decide)) p.le
  linarith only [k,w]

theorem turn_fee (big : 600001 ≤ t) (dim : n ≤ t^300000) :
    2*(↑(t^215190*n^2+0+1:ℕ):ℝ) * tower t 114180 ≤ tower t 114200 := by
  let B := tower t 114180
  have p : 1 ≤ B := tower_one _ _
  have g : 4 ≤ B := le_trans (by norm_num) (tower_big big _ (by decide))
  have l : (↑(t^215190:ℕ):ℝ) ≤ B :=
    strong_dim big (Nat.pow_le_pow_right (by omega) (by decide : 215190 ≤ 300000)) _ (by decide)
  have n' : (n:ℝ) ≤ B := strong_dim big dim _ (by decide)
  rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow n]
  have k := (mul_le_mul l (pow_le_pow_left₀ (by positivity) n' 2)
    (by positivity) (zero_le_one.trans p)).trans_eq (pow_succ' _ 2).symm
  change (↑(t^215190:ℕ):ℝ)*(n:ℝ)^2 ≤ B^3 at k
  calc
    _ ≤ B^4*B := by
      apply mul_le_mul_of_nonneg_right _ (tower_pos _ _).le
      rw [pow_succ' B 3]
      linarith only [k,one_le_pow₀ p (n := 3),mul_le_mul_of_nonneg_right g
        (show 0 ≤ B^3 by positivity)]
    _ = B^5 := (pow_succ _ _).symm
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem turn_integer (p : 0 < ε) (sm : ε ≤ 1) :
    ∃ j : ℕ, 1 ≤ (j:ℝ)*ε ∧ (j:ℝ)*ε ≤ 2 := by
  refine ⟨⌊ε⁻¹⌋₊+1,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  have m := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr p.le)) p.le
  have k := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ε⁻¹).le p.le
  rw [inv_mul_cancel₀ p.ne'] at k m
  exact ⟨k,by linarith⟩

theorem turn_length (big : 600001 ≤ t) (dim : n ≤ t^300000) (i h : ℕ)
    (step : (q:ℝ)*(scalarTrack t i h*tower t 114200) ≤ 2) :
    let L := t^215190*n^2+0+1
    (↑(q*L:ℕ):ℝ)*scalarTrack t i h ≤ (tower t 114180)⁻¹ ∧ q*L ≤ 2^(t^215190) := by
  intro L
  have p := turn_positive big i h
  have width : (↑(q*L:ℕ):ℝ)*scalarTrack t i h ≤ (tower t 114180)⁻¹ := by
    rw [← one_div,le_div_iff₀ (tower_pos _ _)]
    apply le_of_mul_le_mul_right _ (tower_pos t 114200)
    calc
      _ = (q*(scalarTrack t i h*tower t 114200))*(L*tower t 114180) := by rw [Nat.cast_mul]; ring
      _ ≤ 2*(L*tower t 114180) :=
        mul_le_mul_of_nonneg_right step (mul_nonneg (by positivity) (tower_pos _ _).le)
      _ ≤ _ := by rw [← mul_assoc,one_mul]; exact turn_fee big dim
  refine ⟨width,?_⟩
  have le : (↑(q*L:ℕ):ℝ) ≤ tower t 215190 := by
    apply le_of_mul_le_mul_right _ p
    exact width.trans ((inv_le_one_of_one_le₀ (tower_one _ _)).trans
      ((by linarith : 1 ≤ 2+scalarTrack t i h).trans (turn_box big i h)))
  exact Nat.cast_le (α := ℝ) |>.mp (by rw [Nat.cast_pow (2:ℕ),Nat.cast_ofNat]; exact le)

end Sketch
end BGT.Gap.Power.Rotations
