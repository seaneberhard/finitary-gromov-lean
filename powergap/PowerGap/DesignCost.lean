/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProductMean

/-! Bounds for the single finite average that will serve simultaneously in all tensor orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t i h q n m : ℕ} {ε : ℝ}

theorem track_positive (big : 6000001 ≤ t) (i h : ℕ) : 0 < blockTrack t i h :=
  (block_δ big i).trans_le (block_base big i h)

theorem track_box (big : 6000001 ≤ t) (i h : ℕ) :
    2+blockTrack t i h ≤ tower t 1899963*blockTrack t i h := by
  have p := track_positive big i h
  have v := stage_total big
  have e := tensor_power (a := 1165050) (c := 1899963) big v (by decide)
  have k : 3 ≤ tower t 1899963*blockTrack t i h := by
    refine le_trans ?_ (mul_le_mul e (block_base big i h) (block_δ big i).le (tower_pos _ _).le)
    change 3 ≤ (tower t 1165050)^(stageCount t+2) * gap _ (tower t 1165050) i
    unfold gap
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (tower_pos _ _).ne')]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (tower_one _ _))
  have w := mul_le_mul_of_nonneg_right (tower_big big 1899963 (by decide)) p.le
  linarith only [k,w]

theorem design_fee (big : 6000001 ≤ t) (dim : n ≤ t^3000001) :
    2*(↑(t^1899963*n^2+0+1:ℕ):ℝ) * tower t 1164925 ≤ tower t 1164940 := by
  let B := tower t 1164925
  have p : 1 ≤ B := tower_one _ _
  have g : 4 ≤ B := le_trans (by norm_num) (tower_big big _ (by decide))
  have l : (↑(t^1899963:ℕ):ℝ) ≤ B :=
    strong_dim big (Nat.pow_le_pow_right (by omega) (by decide : 1899963 ≤ 3000001)) _ (by decide)
  have n' : (n:ℝ) ≤ B := strong_dim big dim _ (by decide)
  rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow n]
  have k := (mul_le_mul l (pow_le_pow_left₀ (by positivity) n' 2)
    (by positivity) (zero_le_one.trans p)).trans_eq (pow_succ' _ 2).symm
  change (↑(t^1899963:ℕ):ℝ)*(n:ℝ)^2 ≤ B^3 at k
  calc
    _ ≤ B^4*B := by
      apply mul_le_mul_of_nonneg_right _ (tower_pos _ _).le
      rw [pow_succ' B 3]
      linarith only [k,one_le_pow₀ p (n := 3),mul_le_mul_of_nonneg_right g
        (show 0 ≤ B^3 by positivity)]
    _ = B^5 := (pow_succ _ _).symm
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem design_precision (big : 6000001 ≤ t) (dim : n ≤ t^3000001) (ord : q ≤ t^1164730)
    (i h : ℕ) :
    (n:ℝ)^q * (q*blockTrack t i h) ≤ blockTrack t i h * tower t 1164940 := by
  have e := array_size big dim ord
  have v : (q:ℝ) ≤ tower t 1164740 :=
    (Nat.cast_le.mpr ord).trans (polynomial_le_tower big (by decide) _ (by decide))
  rw [mul_comm _ (blockTrack t i h),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (track_positive big _ _).le
  exact (mul_le_mul e v (by positivity) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem design_small (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2) :
    blockTrack t i h*tower t 1164940 ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 1164940 ≤ 1164960))
    (track_positive big i h).le).trans ((test_small big hi st).trans ?_)
  exact inv_le_one_of_one_le₀ (tower_one _ _)

theorem design_move (big : 6000001 ≤ t) (i h : ℕ) (sm : ε ≤ 1)
    (e : ε = blockTrack t i h*tower t 1164940) {δ : ℝ} (d : δ ≤ ε) :
    2*ε+(1+ε)*δ+2*ε ≤ blockTrack t i h*tower t 1164950 := by
  have p := track_positive big i h
  have ep : 0 ≤ ε := (mul_nonneg p.le (tower_pos _ _).le).trans e.ge
  have v : 6*ε ≤ blockTrack t i h*tower t 1164950 := by
    rw [e,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    have b : 6 ≤ tower t 1164940 := le_trans (by norm_num) (tower_big big _ (by decide))
    exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  linarith only [v,mul_le_mul_of_nonneg_left d (show 0 ≤ 1+ε by linarith),
    mul_le_mul_of_nonneg_right sm ep]

theorem integral_step (p : 0 < ε) (sm : ε ≤ 1) :
    ∃ j : ℕ, 1 ≤ (j:ℝ)*ε ∧ (j:ℝ)*ε ≤ 2 := by
  refine ⟨⌊ε⁻¹⌋₊+1,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  have m := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr p.le)) p.le
  have k := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ε⁻¹).le p.le
  rw [inv_mul_cancel₀ p.ne'] at k m
  exact ⟨k,by linarith⟩

theorem design_length (big : 6000001 ≤ t) (dim : n ≤ t^3000001) (i h : ℕ)
    (step : (q:ℝ)*(blockTrack t i h*tower t 1164940) ≤ 2) :
    let L := t^1899963*n^2+0+1
    (↑(q*L:ℕ):ℝ)*blockTrack t i h ≤ (tower t 1164925)⁻¹ ∧ q*L ≤ 2^(t^1899963) := by
  intro L
  have p := track_positive big i h
  have width : (↑(q*L:ℕ):ℝ)*blockTrack t i h ≤ (tower t 1164925)⁻¹ := by
    rw [← one_div,le_div_iff₀ (tower_pos _ _)]
    apply le_of_mul_le_mul_right _ (tower_pos t 1164940)
    calc
      _ = (q*(blockTrack t i h*tower t 1164940))*(L*tower t 1164925) := by rw [Nat.cast_mul]; ring
      _ ≤ 2*(L*tower t 1164925) :=
        mul_le_mul_of_nonneg_right step (mul_nonneg (by positivity) (tower_pos _ _).le)
      _ ≤ _ := by rw [← mul_assoc,one_mul]; exact design_fee big dim
  refine ⟨width,?_⟩
  have le : (↑(q*L:ℕ):ℝ) ≤ tower t 1899963 := by
    apply le_of_mul_le_mul_right _ p
    exact width.trans ((inv_le_one_of_one_le₀ (tower_one _ _)).trans
      ((by linarith : 1 ≤ 2+blockTrack t i h).trans (track_box big i h)))
  exact Nat.cast_le (α := ℝ) |>.mp (by rw [Nat.cast_pow (2:ℕ),Nat.cast_ofNat]; exact le)

end Sketch
end BGT.Gap.Power.Rotations
