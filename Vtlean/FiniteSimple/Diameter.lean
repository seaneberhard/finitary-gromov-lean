import Vtlean.FiniteSimple.Growth

/-!
# The diameter upper bound

Evaluate growth at the diameter. A shortest path is simple, so its
length is strictly less than the group order. This comparison allows
the logarithmic correction to be evaluated at the group order.
-/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Vtlean.FiniteSimple
universe u
variable {G : Type u} [Group G]

variable [Finite G] [IsSimpleGroup G] {S : Finset G}

/-- The squared inequality before taking a square root, at the
same coefficient used in the short series. -/
theorem diameter_squared (hna : ¬ IsMulCommutative G)
    (hs : Subgroup.closure (S : Set G) = ⊤) :
    growthConstant * (log ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ))^2 ≤
      log (Nat.card G : ℝ) * (log (exp 1 + log (Nat.card G : ℝ)))^4 := by
  let D := (SimpleGraph.mulCayley (S : Set G)).diam
  have hD : 1 ≤ (D : ℝ) := Nat.one_le_cast.mpr (diam_pos hs)
  have hcard : (D : ℝ) ≤ (Nat.card G : ℝ) := Nat.cast_le.mpr (diam_lt_order hs).le
  have hlog := Real.log_nonneg hD
  have horder := Real.log_nonneg (hD.trans hcard)
  have hcomp := Real.log_le_log (zero_lt_one.trans_le hD) hcard
  have hp := ell_pos hlog
  have h := growth_at hna hs hD le_rfl
  rw [card_at_diam hs] at h
  exact ((div_le_iff₀ (pow_pos hp 4)).mp h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (ell_mono hlog hcomp) 4) horder)

/-- Concrete absolute constant for the diameter bound. -/
theorem diameter_explicit (hna : ¬ IsMulCommutative G)
    (hs : Subgroup.closure (S : Set G) = ⊤) :
    log ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤
      exp 4500000 * √(log (Nat.card G : ℝ)) * (log (exp 1 + log (Nat.card G : ℝ)))^2 := by
  have hz : 0 ≤ log (Nat.card G : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Nat.card_pos)
  have hb := (mul_le_mul_of_nonneg_right growthConstant_lower (sq_nonneg _)).trans
    (diameter_squared hna hs)
  rw [Real.exp_neg, inv_mul_le_iff₀ (exp_pos _)] at hb
  have he : exp 9000000 = (exp 4500000)^2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [he] at hb
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hz]
  exact hb.trans_eq (by ring)

/-- Equivalent upper bound on the diameter itself. -/
theorem diameter_exp (hna : ¬ IsMulCommutative G)
    (hs : Subgroup.closure (S : Set G) = ⊤) :
    ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤
      exp (exp 4500000 * √(log (Nat.card G : ℝ)) *
        (log (exp 1 + log (Nat.card G : ℝ)))^2) :=
  (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (diam_pos hs))).mp (diameter_explicit hna hs)

/-- The second conclusion of Eberhard–Manners, Theorem simple. -/
theorem diameter :
    ∃ C : ℝ, 0 < C ∧
      ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
        ¬ IsMulCommutative G →
        ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
          log ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤
            C * √(log (Nat.card G : ℝ)) * (log (exp 1 + log (Nat.card G : ℝ)))^2 :=
  ⟨exp 4500000, exp_pos _, fun hna _ hs => diameter_explicit hna hs⟩

/-- Both conclusions with absolute constants chosen before all groups,
markings and radii, including real radii equal to the diameter. -/
theorem growth_and_diameter :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
        ¬ IsMulCommutative G →
        ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
          (∀ R : ℝ, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) →
            b * (log R)^2 / (log (exp 1 + log R))^4 ≤ log ((ball S R).card : ℝ)) ∧
          log ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤
            C * √(log (Nat.card G : ℝ)) * (log (exp 1 + log (Nat.card G : ℝ)))^2 :=
  ⟨exp (-9000000), exp 4500000, exp_pos _, exp_pos _, fun hna _ hs =>
    ⟨fun _ hr hd => growth_explicit hna hs hr hd, diameter_explicit hna hs⟩⟩

end Vtlean.FiniteSimple
