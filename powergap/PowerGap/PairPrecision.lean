/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RecordBounds
public import PowerGap.CaptureCost

/-! Tolerances for fixing the spectral space and then capturing its exceptional outputs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t i h m d : ℕ}

theorem mass_scale_floor (big : 6000001 ≤ t) (i : ℕ) :
    (tower t 1608000)⁻¹ ≤ (outer big).δ i := by
  let z := tower t 913050
  have p : 1 ≤ z := tower_one _ _
  have tp : 1 ≤ t := by omega
  have cheap := stage_total big
  have e : z^(reservedStages t+2) ≤ tower t 1608000 := by
    unfold z tower
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left _ cheap).trans
        ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide))))
  change _ ≤ gap _ z i
  rw [gap,← one_div]
  apply div_le_div₀ (by positivity) _ (by positivity) e
  linarith only [show 1 ≤ z^i from one_le_pow₀ p]

theorem mass_record {d : ℕ} (big : 6000001 ≤ t) (dim : m ≤ t^(pairIndex t d)) {k : ℕ} (cols : k ≤ t^(columnIndex t d)) :
    (t^1608000+3)*(k*m) ≤ t^(cellIndex t d) := by
  have tp : 0 < t := by omega
  have a : t^1608000+3 ≤ t^1608001 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul a (Nat.mul_le_mul cols dim)).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right tp (record_index t d)

theorem mass_fit (big : 6000001 ≤ t) (i h : ℕ) :
    (tower t 1608000)⁻¹+2*(blockTrack t i h*tower t 913010) ≤
      blockTrack t i h*tower t 913015 := by
  have a := (mass_scale_floor big i).trans (block_base big i h)
  have b : 3*tower t 913010 ≤ tower t 913015 := by
    have e := le_trans (show (3:ℝ) ≤ 80000 by norm_num) (tower_big big 913010 (by decide))
    exact (mul_le_mul_of_nonneg_right e (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have p := (block_δ big i).le.trans (block_base big i h)
  have j := le_mul_of_one_le_right p (tower_one t 913010)
  linarith only [a,j,mul_le_mul_of_nonneg_left b p]

theorem mass_fits (big : 6000001 ≤ t) (i h : ℕ) :
    (tower t 1608000)⁻¹+2*(blockTrack t i h*tower t 913010) ≤
      blockTrack t i h*tower t 913035 := by
  have a := (mass_scale_floor big i).trans (block_base big i h)
  have b : 3*tower t 913010 ≤ tower t 913035 := by
    have e := le_trans (show (3:ℝ) ≤ 80000 by norm_num) (tower_big big 913010 (by decide))
    exact (mul_le_mul_of_nonneg_right e (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have p := (block_δ big i).le.trans (block_base big i h)
  have j := le_mul_of_one_le_right p (tower_one t 913010)
  linarith only [a,j,mul_le_mul_of_nonneg_left b p]

theorem mass_capture (big : 6000001 ≤ t) (dim : d ≤ t^3000001) (st : h ≤ 2) :
    (d:ℝ)^2 * (((tower t 912860)⁻¹)⁻¹*(tower t 912850*(blockTrack t i h*tower t 913025))) ≤
      (outer big).τ i-4*blockTrack t i h := by
  let B := tower t 913035
  let a := blockTrack t i h
  have bp : 1 ≤ B := tower_one _ _
  have b : 0 < B := tower_pos _ _
  have p : 0 ≤ a := (block_δ big i).le.trans (block_base big i h)
  have c : 20*B^6*a ≤ (outer big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 913035 (by decide)))
      (block_δ big i).le (block_limit big i) st).2
  rw [inv_inv,le_sub_iff_add_le]
  calc
    _ ≤ B^2 * (B*(B*(a*B))) + 4*a := by
      have p₁ := tower_pos t 912850
      have p₂ := tower_pos t 913025
      have p₃ := tower_pos t 912860
      change _ + 4*a ≤ _
      gcongr
      · exact strong_dim big dim 913035 (by decide)
      all_goals exact tower_mono big (by decide)
    _ = (B^5 + 4)*a := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (by
      linarith only [one_le_pow₀ bp (n := 5),pow_le_pow_right₀ bp (by decide : 5 ≤ 6)]) p) c

theorem mass_peel (big : 6000001 ≤ t) (dim : d ≤ t^3000001) (i h : ℕ) :
    8*(d:ℝ)^4*(blockTrack t i h*tower t 913015) ≤ blockTrack t i h*tower t 913025 := by
  let A := tower t 913015
  let w := blockTrack t i h
  have e : 0 ≤ w := (block_δ big i).le.trans (block_base big i h)
  have p : 0 < A := tower_pos _ _
  have r : 8 ≤ A := le_trans (by norm_num) (tower_big big 913015 (by decide))
  have v : (d:ℝ) ≤ A := strong_dim big dim 913015 (by decide)
  calc
    _ ≤ A*A^4*(w*A) := by change 8*(d:ℝ)^4*(w*A) ≤ _; gcongr
    _ = w*A^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tower_raise big (by decide) (by omega)) e

theorem mass_dim (big : 6000001 ≤ t) (dim : t^1619996 ≤ d) : 1024*(8*t^(splitSize t d)) ≤ d := by
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 1024*8 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (split_power big dim (by omega)))

end Sketch
end BGT.Gap.Power.Rotations
