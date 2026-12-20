/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankSchedule
public import PowerGap.StrongStages

/-! Scalar stages for either split threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {n : ℕ}

def blockTrack (t i h : ℕ) := stepError (gap (stageCount t) (tower t 1165050) i) (tower t 1165035) h
theorem block_limit (big : 6000001 ≤ t) (i : ℕ) :
    (outer big).δ i*(tower t 1165035)^24 ≤ (outer big).τ i := by
  let z := tower t 1165050
  let B := tower t 1165035
  change gap _ z i*B^24 ≤ cut _ z i
  have zp : 0 < z := tower_pos _ _
  have b : 3 ≤ B := le_trans (by norm_num) (tower_big big 1165035 (by decide))
  have fit : 3*B^24 ≤ z := (mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ B^24)).trans
      ((pow_succ' B 24).symm.le.trans (tower_raise big (by decide) (by omega)))
  rw [gap_exact zp,mul_right_comm]
  apply mul_le_of_le_one_left (by unfold cut; positivity)
  rw [div_mul_eq_mul_div,div_le_one zp]
  exact fit


theorem block_δ (big : 6000001 ≤ t) (i : ℕ) : 0 < (outer big).δ i := by
  change 0 < gap _ (tower t 1165050) i
  have p := tower_pos t 1165050
  unfold gap
  positivity

def blockStages (r : ℕ) (big : 6000001 ≤ t) (dim : n ≤ t^3000001) (hi : i < stageCount t) :
    Stages n (t^r) ((outer big).τ i) :=
  scaleStages (pow_pos (by omega : 0 < t) _) (tower_one t 4) (strong_dim big dim 4 (by decide))
    (le_trans (by norm_num) (tower_big big 1165035 (by decide)))
    (tower_raise big (by decide) (by omega)) (block_δ big i).le (block_limit big i)
    ((stageCount_range big hi).2.trans (by norm_num))


theorem block_base (big : 6000001 ≤ t) (i h : ℕ) :
    (outer big).δ i ≤ blockTrack t i h :=
  le_mul_of_one_le_right (block_δ big i).le (one_le_pow₀ (one_le_pow₀ (tower_one _ _)))

theorem block_width {ρ : ℝ} (big : 6000001 ≤ t) (hi : i < stageCount t)
    (w : 7/20000 ≤ ρ) {h : ℕ} (low : h ≤ 2) :
    (weak big).ρ 0 + 4*blockTrack t i h + ((2:ℝ)^18)⁻¹ ≤ ρ := by
  have b := tower_big big 1165035 (by decide)
  have a := stepError_hold (le_trans (by norm_num) b) (block_δ big i).le (block_limit big i) low
  have l := (stageCount_range big hi).2
  have u : (weak big).ρ 0 = 3/10000 := by
    change widthAt (t^300000) 3 0 = _
    norm_num [widthAt]
  have e : blockTrack t i h ≤ 1/1600000 := by
    change stepError ((outer big).δ i) (tower t 1165035) h ≤ _
    linarith only [a.1,a.2,l]
  linarith only [w,u,e]

def adjustedWidth (t i h q : ℕ) : ℝ :=
  16*(q:ℝ)*blockTrack t i h + 2*(((2^(t^1899975):ℕ):ℝ)^100)⁻¹

end BGT.Gap.Power.Rotations
