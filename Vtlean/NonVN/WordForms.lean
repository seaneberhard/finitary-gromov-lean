import Vtlean.NonVN.IntegerGrowth

/-!
# Equivalent word balls and an effective fixed-loss consequence

The all-scale result implies uniform fixed-loss estimates in the direction
from the new theorem to the older shape. This file is independent of any
definition of virtual polycyclicity.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- Word-length definition using a finite set of generators described
as a set. It uses no padding and no floor operation. -/
def wordSet (S : Set G) (R : ℝ) : Set G :=
  {x | ∃ w : List G, (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ (w.length : ℝ) ≤ R ∧ w.prod = x}

theorem wordSet_eq (S : Set G) (hS : S.Finite) {R : ℝ} (hr : 0 ≤ R) :
    wordSet S R = (ball hS.toFinset R : Set G) := by
  ext x
  simp only [wordSet, Set.mem_ofPred_eq, Finset.mem_coe, mem_ball_iff hr, hS.mem_toFinset]

theorem wordSet_finite (S : Set G) (hS : S.Finite) {R : ℝ} (hr : 0 ≤ R) :
    (wordSet S R).Finite := by
  rw [wordSet_eq S hS hr]
  exact Finset.finite_toSet _

/-- A form using only membership in a word ball. It can identify the
result with an existing project's finite word balls by extensionality. -/
theorem ball_eq_of_mem (S : Finset G) (B : Finset G) {R : ℝ} (hr : 0 ≤ R)
    (hB : ∀ x, x ∈ B ↔ ∃ w : List G,
      (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ (w.length : ℝ) ≤ R ∧ w.prod = x) :
    B = ball S R := Finset.ext fun x => (hB x).trans (mem_ball_iff hr).symm

/-- The draft's formulation with arbitrary finite sets, cardinality of a
set and a list of letters of length at most the real radius. -/
theorem nonVN_growth_words :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Set G),
        S.Finite → Subgroup.closure S = ⊤ → ¬ Group.IsVirtuallyNilpotent G →
        ∀ R : ℝ, 1 ≤ R →
          b * (log R)^2 / (log (exp 1 + log R))^4 ≤ log ((wordSet S R).ncard : ℝ) := by
  refine ⟨growthConstant, growthConstant_pos, ?_⟩
  intro G _ S hf hs hg R hr
  rw [wordSet_eq S hf (zero_le_one.trans hr), Set.ncard_coe_finset]
  exact growth_at hf.toFinset (by rwa [hf.coe_toFinset]) hg R hr

/-- A quantitative log-power comparison for growth and diameter estimates. -/
theorem log_power_estimate {x η : ℝ} (hx : 1 ≤ x) (he : 0 < η) (he1 : η ≤ 1) :
    ((η/4) * ell x)^4 ≤ x ^ η := by
  have hp := one_pos.trans_le hx
  have hx1 : exp 1 + x ≤ 2 * exp 1 * x := by
    have he2 : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
    nlinarith only [hx, he2, mul_le_mul_of_nonneg_left hx (exp_pos 1).le,
      mul_le_mul_of_nonneg_right he2 hp.le]
  have hu : ell x ≤ 2 + log x := by
    have h := Real.log_le_log (by positivity) hx1
    rw [log_mul (by positivity) hp.ne', log_mul (by norm_num) (exp_pos 1).ne', log_exp] at h
    unfold ell
    linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (η/4))
  rw [log_rpow hp] at h
  have hb : η / 4 * ell x ≤ x ^ (η/4) := by
    linarith only [h, he1, mul_le_mul_of_nonneg_left hu he.le]
  have hq := ell_pos hp.le
  calc
    _ ≤ (x ^ (η/4)) ^ 4 := pow_le_pow_left₀ (by positivity) hb _
    _ = x ^ η := by
      rw [← Real.rpow_mul_natCast hp.le]
      congr 1
      norm_num

/-- Explicit dependence on the loss parameter in the fixed-loss shape.
This is a consequence of the uniform estimate, in the non-VN setting. -/
theorem nonVN_growth_two_sub {η : ℝ} (hη : 0 < η) (hηmax : η ≤ 1)
    (S : Finset G) (hs : Subgroup.closure (S : Set G) = ⊤)
    (hg : ¬ Group.IsVirtuallyNilpotent G) (R : ℝ) (hr : 1 ≤ R) :
    exp (exp (-9000000) * (η/4)^4 * (log R)^(2 - η)) ≤ ((ball S R).card : ℝ) := by
  apply (Real.le_log_iff_exp_le (card_pos S R)).mp
  rcases le_total (log R) 1 with h | h
  · have hl := log_nonneg hr
    have hη4 : (η/4)^4 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have hb : exp (-9000000) * (η/4)^4 ≤ 1 :=
      mul_le_one₀ (Real.exp_le_one_iff.mpr (by norm_num)) (by positivity) hη4
    refine le_trans (mul_le_of_le_one_left (Real.rpow_nonneg hl _) hb) ?_
    refine (Real.rpow_le_self_of_le_one hl h (by linarith)).trans ?_
    exact Real.log_le_log (by linarith) (radius_lt_card hs (nonVN_not_full hg S R)
      (zero_le_one.trans hr)).le
  · have hp := one_pos.trans_le h
    have hq := ell_pos hp.le
    have ha := log_power_estimate h hη hηmax
    rw [mul_pow] at ha
    refine le_trans ?_ (growth_explicit S hs hg R hr)
    rw [Real.rpow_sub hp, Real.rpow_two]
    change exp (-9000000) * (η / 4)^4 * (log R ^ 2 / log R ^ η) ≤
      exp (-9000000) * log R ^ 2 / (ell (log R))^4
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = exp (-9000000) * log R ^ 2 * ((η / 4)^4 * ell (log R)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

end Vtlean.NonVN
