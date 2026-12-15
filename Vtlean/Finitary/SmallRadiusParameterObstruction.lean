import Vtlean.Finitary.ManuscriptGrowthEndpoints

/-! # The actual small-radius obstruction to negative logarithmic powers -/

namespace Vtlean.Finitary

open scoped Pointwise

/-- At errors above two, no positive coefficient gives the proposed growth
bound at every real radius at least one. This applies to every finite set,
since its actual inverse-adjoined ball is constant between radii one and two. -/
theorem exists_small_radius_growth_violation {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {η b : ℝ} (hη : 2 < η) (hb : 0 < b) :
    ∃ R : ℝ, 1 < R ∧ R < 2 ∧
      ((manuscriptWordBall S R).card : ℝ) < Real.exp (b * (Real.log R) ^ (2 - η)) := by
  let B : ℝ := (manuscriptWordBall S 1).card
  have hB : 1 ≤ B := by
    change (1 : ℝ) ≤ ((manuscriptWordBall S 1).card : ℝ)
    rw [manuscriptWordBall_eq_wordBall]
    exact_mod_cast Finset.one_le_card.mpr ⟨1, wordBall_one_mem (S ∪ S⁻¹) _⟩
  have hBp : 0 < B := by linarith
  let M := Real.log B + 1
  have hM : 0 < M := by dsimp only [M]; linarith [Real.log_nonneg hB]
  let q := η - 2
  have hq : 0 < q := by dsimp only [q]; linarith
  let T := (b / M) ^ (1 / q)
  have hT : 0 < T := Real.rpow_pos_of_pos (div_pos hb hM) _
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let L := min T (Real.log 2) / 2
  have hmin : 0 < min T (Real.log 2) := lt_min hT hlog2
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLT : L < T := by dsimp only [L]; linarith [min_le_left T (Real.log 2)]
  have hL2 : L < Real.log 2 := by dsimp only [L]; linarith [min_le_right T (Real.log 2)]
  have hroot : T ^ q = b / M := by
    dsimp only [T]
    rw [← Real.rpow_mul (div_nonneg hb.le hM.le)]
    have hcancel : (1 / q) * q = 1 := by field_simp
    rw [hcancel, Real.rpow_one]
  have hpow : L ^ q < b / M := by
    simpa only [hroot] using Real.rpow_lt_rpow hL.le hLT hq
  have hfrac : M < b / L ^ q := by
    apply (lt_div_iff₀ (Real.rpow_pos_of_pos hL q)).mpr
    have h := (lt_div_iff₀ hM).mp hpow
    nlinarith
  have hpower : b * L ^ (2 - η) = b / L ^ q := by
    rw [show 2 - η = -q by dsimp only [q]; ring, Real.rpow_neg hL.le]
    ring
  let R := Real.exp L
  have hR : 1 < R := Real.one_lt_exp_iff.mpr hL
  have hR2 : R < 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hL2
  have hfloor : ⌊R⌋₊ = 1 := by
    have hlo : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR.le)
    have hhi : ⌊R⌋₊ < 2 := (Nat.floor_lt (by linarith : 0 ≤ R)).mpr hR2
    omega
  have hball : ((manuscriptWordBall S R).card : ℝ) = B := by
    simp only [manuscriptWordBall, hfloor, Nat.floor_one, B]
  refine ⟨R, hR, hR2, ?_⟩
  rw [hball, show Real.log R = L by exact Real.log_exp L, hpower]
  have hlog : Real.log B < b / L ^ q := by dsimp only [M] at hfrac; linarith
  simpa only [Real.exp_log hBp] using Real.exp_lt_exp.mpr hlog

end Vtlean.Finitary
