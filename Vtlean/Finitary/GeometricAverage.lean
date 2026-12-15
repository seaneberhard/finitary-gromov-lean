import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometrically weighted averages of a Banach-space contraction

The geometric series is taken in operator norm. These results do not assert
trace-norm convergence, which requires additional trace-class estimates.
-/

namespace Vtlean.Finitary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The normalized geometric average with discount parameter `a`. -/
noncomputable def discountedAverage (Φ : X →L[ℝ] X) (a : ℝ) : X →L[ℝ] X :=
  (1 - a) • ∑' n : ℕ, (a • Φ) ^ n

omit [CompleteSpace X] in
theorem discounted_contraction_norm_lt {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : ‖a • Φ‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hΦ ha).trans_lt (by simpa using ha1)

theorem discountedAverage_summable {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Summable (fun n : ℕ => (a • Φ) ^ n) :=
  summable_geometric_of_norm_lt_one (discounted_contraction_norm_lt hΦ ha ha1)

/-- Evaluation of the operator series gives the stated normalized vector series. -/
theorem discountedAverage_hasSum {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (x : X) :
    HasSum (fun n : ℕ => ((1 - a) * a ^ n) • (Φ ^ n) x) (discountedAverage Φ a x) := by
  have h := ((ContinuousLinearMap.apply ℝ X x).hasSum
    (discountedAverage_summable hΦ ha ha1).hasSum).const_smul (1 - a)
  simpa only [ContinuousLinearMap.apply_apply, smul_pow, smul_apply, smul_smul,
    discountedAverage] using h

theorem discountedAverage_left_identity {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    (1 - a • Φ) * discountedAverage Φ a = (1 - a) • 1 := by
  rw [discountedAverage, mul_smul_comm,
    mul_neg_geom_series _ (discounted_contraction_norm_lt hΦ ha ha1)]

theorem discountedAverage_right_identity {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    discountedAverage Φ a * (1 - a • Φ) = (1 - a) • 1 := by
  rw [discountedAverage, smul_mul_assoc,
    geom_series_mul_neg _ (discounted_contraction_norm_lt hΦ ha ha1)]

theorem discountedAverage_fixed {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (x : X) :
    discountedAverage Φ a x = (1 - a) • x + a • Φ (discountedAverage Φ a x) := by
  have h := congrArg (fun T : X →L[ℝ] X => T x)
    (discountedAverage_left_identity hΦ ha ha1)
  simp only [mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, smul_apply] at h
  exact sub_eq_iff_eq_add.mp h

theorem discountedAverage_norm_le {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (x : X) :
    ‖discountedAverage Φ a x‖ ≤ ‖x‖ := by
  have hΦx : ‖Φ (discountedAverage Φ a x)‖ ≤ ‖discountedAverage Φ a x‖ := by
    exact (Φ.le_opNorm _).trans (by nlinarith [norm_nonneg (discountedAverage Φ a x)])
  have htriangle := norm_add_le ((1 - a) • x) (a • Φ (discountedAverage Φ a x))
  rw [← discountedAverage_fixed hΦ ha ha1 x] at htriangle
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg (sub_nonneg.mpr ha1.le)] at htriangle
  nlinarith

theorem discountedAverage_opNorm_le {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : ‖discountedAverage Φ a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa using discountedAverage_norm_le hΦ ha ha1 x

/-- The resolvent identity comparing two discount parameters. -/
theorem discountedAverage_compare {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (x : X) :
    (1 - b) • discountedAverage Φ a x =
      (1 - a) • discountedAverage Φ b x +
        (a - b) • discountedAverage Φ a (Φ (discountedAverage Φ b x)) := by
  have hbEq := congrArg (discountedAverage Φ a) (discountedAverage_fixed hΦ hb hb1 x)
  have haEq := congrArg (fun T : X →L[ℝ] X => T (discountedAverage Φ b x))
    (discountedAverage_right_identity hΦ ha ha1)
  simp only [mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, smul_apply, map_sub, map_smul] at haEq
  simp only [map_add, map_smul] at hbEq
  rw [← haEq, hbEq]
  simp only [sub_smul]
  abel

theorem discountedAverage_norm_antitone {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha1 : a < 1) (x : X) :
    ‖discountedAverage Φ a x‖ ≤ ‖discountedAverage Φ b x‖ := by
  have ha := hb.trans hba
  have hb1 := hba.trans_lt ha1
  have hΦx : ‖Φ (discountedAverage Φ b x)‖ ≤ ‖discountedAverage Φ b x‖ :=
    (Φ.le_opNorm _).trans (by nlinarith [norm_nonneg (discountedAverage Φ b x)])
  have hinner := (discountedAverage_norm_le hΦ ha ha1
    (Φ (discountedAverage Φ b x))).trans hΦx
  have htriangle := norm_add_le ((1 - a) • discountedAverage Φ b x)
    ((a - b) • discountedAverage Φ a (Φ (discountedAverage Φ b x)))
  rw [← discountedAverage_compare hΦ ha ha1 hb hb1 x] at htriangle
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha1.le),
    abs_of_nonneg (sub_nonneg.mpr hb1.le), abs_of_nonneg (sub_nonneg.mpr hba)] at htriangle
  nlinarith

/-- Time parametrization used for the manuscript's geometric covariance. -/
noncomputable def geometricTimeAverage (Φ : X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  discountedAverage Φ (1 - t⁻¹)

theorem geometricTimeAverage_discount_bounds {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ 1 - t⁻¹ ∧ 1 - t⁻¹ < 1 := by
  have htp : 0 < t := by linarith
  have hlo : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hhi : 0 < t⁻¹ := inv_pos.mpr htp
  constructor <;> linarith

theorem geometricTimeAverage_hasSum {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) (x : X) :
    HasSum (fun n : ℕ => (t⁻¹ * (1 - t⁻¹) ^ n) • (Φ ^ n) x)
      (geometricTimeAverage Φ t x) := by
  obtain ⟨ha, ha1⟩ := geometricTimeAverage_discount_bounds ht
  simpa only [geometricTimeAverage, sub_sub_cancel] using discountedAverage_hasSum hΦ ha ha1 x

theorem geometricTimeAverage_resolvent {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) (x : X) :
    x = t • geometricTimeAverage Φ t x - (t - 1) • Φ (geometricTimeAverage Φ t x) := by
  obtain ⟨ha, ha1⟩ := geometricTimeAverage_discount_bounds ht
  have h := congrArg (fun y : X => t • y) (discountedAverage_fixed hΦ ha ha1 x)
  have ht0 : t ≠ 0 := by linarith
  have heq : t * (1 - t⁻¹) = t - 1 := by field_simp
  simp only [smul_add, smul_smul, sub_sub_cancel, mul_inv_cancel₀ ht0, one_smul, heq] at h
  exact (eq_sub_iff_add_eq).mpr h.symm

theorem geometricTimeAverage_norm_le {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) (x : X) : ‖geometricTimeAverage Φ t x‖ ≤ ‖x‖ := by
  obtain ⟨ha, ha1⟩ := geometricTimeAverage_discount_bounds ht
  exact discountedAverage_norm_le hΦ ha ha1 x

theorem geometricTimeAverage_norm_antitone {Φ : X →L[ℝ] X} (hΦ : ‖Φ‖ ≤ 1)
    {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (x : X) :
    ‖geometricTimeAverage Φ t x‖ ≤ ‖geometricTimeAverage Φ s x‖ := by
  obtain ⟨ha, ha1⟩ := geometricTimeAverage_discount_bounds (hs.trans hst)
  obtain ⟨hb, _⟩ := geometricTimeAverage_discount_bounds hs
  have hinv : t⁻¹ ≤ s⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by linarith : 0 < s) hst
  exact discountedAverage_norm_antitone hΦ hb (by linarith) ha1 x

end Vtlean.Finitary
