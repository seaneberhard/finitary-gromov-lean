import Vtlean.NonVN.ShortSeries
import Vtlean.NonVN.CyclicStep

/-!
# Growth outside virtual nilpotence, uniformly at every real radius

The new cyclic extension estimate has an exponential threshold in the
number of infinite factors. The common series bounds that number by
twice the degree. This suffices for the pointwise result.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {K : Subgroup G} {R d : ℝ} {S : Finset G}

/-- The single radius R^(1/2) works at every cyclic factor. -/
theorem Series.ascend_uniform {q : ℕ} (s : Series (ball S (short R)) ⊥ K q)
    (hd : 1 ≤ d) (hR : 1 < R) (hL : 2000*d ≤ log R)
    (hv : ((ball S R).card : ℝ) ≤ R ^ d) : BoundedVN K q := by
  induction s with
  | refl => exact bot_bounded _
  | @snoc J K q prev step ih =>
    by_cases hz : J.relIndex K = 0
    · obtain ⟨t,ht,hcyc⟩ := step.infinite hz
      have hq := prev.few_infinite hd hR (by linarith) hv
      have hth : 200*(2*d+q) ≤ log (common R) := by
        rw [log_common hR.le]
        linarith
      have hh := Extension.cyclic_extension step.le step.normal hcyc prev.generates ih
        (by linarith : 1 ≤ 2*d) (one_le_common hR.le) hth
        (common_volume hR hv (short_marking J ht))
      simpa [cost,hz] using hh
    · simpa [cost,hz] using ih.finite_step step.le hz

/-- The chosen number depends only on numerical constants in the proof.
It is defined in the absence of any group, radius or universe argument. -/
def growthConstant : ℝ :=
  (2*exp 1200000/(calibrationScale (exp 1200000) ((1/400000)/52))^2)/100

theorem growthConstant_calibrated :
    Calibration (exp 1200000) ((1/400000)/52)
      (calibrationScale (exp 1200000) ((1/400000)/52))
      (2*exp 1200000/(calibrationScale (exp 1200000) ((1/400000)/52))^2) :=
  calibration_at_scale (Real.one_le_exp (by norm_num)) (by norm_num)

theorem growthConstant_pos : 0 < growthConstant :=
  div_pos growthConstant_calibrated.pos (by norm_num)

theorem growthConstant_small : 2000*growthConstant ≤ 1 := by
  unfold growthConstant
  linarith only [growthConstant_calibrated.small]

theorem uniform_series : ShortSeries.{u} growthConstant :=
  shorten growthConstant_calibrated.pos (full_series_of_reduction growthConstant_calibrated word_reduction)

/-- The small-volume implication, including finite groups. -/
theorem virtually_nilpotent_of_small_ball (hS : Subgroup.closure (S : Set G) = ⊤)
    (hR : 1 < R) (hsmall : log ((ball S R).card:ℝ) < growthTerm growthConstant R) :
    Group.IsVirtuallyNilpotent G := by
  by_contra hG
  have hd := degree_ge_one hS (nonVN_not_full hG S R) hR
  have hf := direct_failure hR growthConstant_pos.le hsmall
  have hL : 2000 * degree S R ≤ log R := by
    linarith only [hf,mul_le_mul_of_nonneg_right growthConstant_small (log_nonneg hR.le)]
  obtain ⟨q,hq⟩ := uniform_series S R hS hR hsmall
  exact hG (hq.ascend_uniform hd hR hL (volume_eq_rpow S hR).le).top

theorem growth_at (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hG : ¬ Group.IsVirtuallyNilpotent G) (R : ℝ) (hR : 1 ≤ R) :
    growthTerm growthConstant R ≤ log ((ball S R).card : ℝ) := by
  rcases hR.eq_or_lt with rfl | hR
  · exact growth_at_one _ _
  exact le_of_not_gt fun h => hG (virtually_nilpotent_of_small_ball hS hR h)

/-- Eberhard–Manners, Corollary non-vn. The logarithms are natural.
The symmetric word ball uses real radii rounded down. -/
theorem nonVN_growth :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ Group.IsVirtuallyNilpotent G →
        ∀ R : ℝ, 1 ≤ R →
          b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4 ≤
            Real.log ((ball S R).card : ℝ) :=
  ⟨growthConstant,growthConstant_pos,growth_at⟩

theorem nonVN_growth_exp :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ Group.IsVirtuallyNilpotent G →
        ∀ R : ℝ, 1 ≤ R →
          Real.exp (b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4) ≤
            ((ball S R).card : ℝ) :=
  ⟨growthConstant,growthConstant_pos,fun S hs hg R hr => growth_iff_exp.mp (growth_at S hs hg R hr)⟩

theorem nonVN_growth_rpow :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ Group.IsVirtuallyNilpotent G →
        ∀ R : ℝ, 1 ≤ R →
          R ^ (b * Real.log R / (Real.log (Real.exp 1 + Real.log R))^4) ≤
            ((ball S R).card : ℝ) :=
  ⟨growthConstant,growthConstant_pos,
    fun S hs hg R hr => (growth_iff_rpow hr).mp (growth_at S hs hg R hr)⟩

theorem target : Target.{u} := nonVN_growth

end Vtlean.NonVN
