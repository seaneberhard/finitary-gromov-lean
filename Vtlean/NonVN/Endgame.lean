import Vtlean.NonVN.Ascent

/-!
# The literal target from the two mathematical inputs

The constants are chosen before all groups, markings and radii. This file
proves implications. Neither substantive input is assumed globally.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- Intermediate conclusion proved by the dyadic induction in §8.
Every factor has its representatives in B_S(R). -/
def FullRadiusSeries (b : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] (S : Finset G) (R : ℝ),
    Subgroup.closure (S : Set G) = ⊤ → 1 < R →
    log ((ball S R).card : ℝ) < growthTerm b R → HasSeries (ball S R)

/-- Proposition 1.4 of the December draft. -/
def ShortSeries (b : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] (S : Finset G) (R : ℝ),
    Subgroup.closure (S : Set G) = ⊤ → 1 < R →
    log ((ball S R).card : ℝ) < growthTerm b R → HasSeries (ball S (short R))

theorem shorten {b : ℝ} (hb : 0 < b) (h : FullRadiusSeries.{u} b) :
    ShortSeries.{u} (b/100) := by
  intro G inst S R hS hR hsmall
  exact h S (short R) hS (one_lt_short hR) (tenth_failure hR hb.le hsmall)

/-- The only use of the nilpotence input is through the cyclic steps of
the same subnormal series. No assumption on a residual quotient or the
soluble radical appears. -/
theorem pointwise_of_short {b C : ℝ} (hC : 1 ≤ C)
    (hs : ShortSeries.{u} b) (hST : CyclicExtension.{u} C)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hG : ¬ Group.IsVirtuallyNilpotent G) (R : ℝ) (hR : 1 ≤ R) :
    growthTerm (min b (1/(10*C))) R ≤ log ((ball S R).card : ℝ) := by
  have hc : 0 < 10 * C := by linarith
  rcases hR.eq_or_lt with rfl | hR
  · exact growth_at_one _ _
  by_contra! hsmall
  have hseries := hs S R hS hR (hsmall.trans_le (growthTerm_mono (min_le_left _ _)))
  have hd := degree_ge_one hS (nonVN_not_full hG S R) hR
  have hf := direct_failure hR (show 0 ≤ 1 / (10*C) by positivity)
    (hsmall.trans_le (growthTerm_mono (min_le_right _ _)))
  have hL : 10 * C * degree S R ≤ log R := by
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hc] at hf
    exact (mul_comm _ _).le.trans hf.le
  exact hG (ascend_top hseries hC hST hd hR hL (volume_eq_rpow S hR).le)

/-- Corollary non-vn reduced to the short series and Shalom–Tao input. -/
theorem of_short_and_cyclic {b C : ℝ} (hb : 0 < b) (hC : 1 ≤ C)
    (hs : ShortSeries.{u} b) (hST : CyclicExtension.{u} C) : Target.{u} := by
  have hc : 0 < C := by linarith
  exact ⟨min b (1/(10*C)), lt_min hb (by positivity), fun S => pointwise_of_short hC hs hST S⟩

/-- Same theorem with the original full-scale induction conclusion. -/
theorem of_full_and_cyclic {b C : ℝ} (hb : 0 < b) (hC : 1 ≤ C)
    (hs : FullRadiusSeries.{u} b) (hST : CyclicExtension.{u} C) : Target.{u} :=
  of_short_and_cyclic (by positivity) hC (shorten hb hs) hST

end Vtlean.NonVN
