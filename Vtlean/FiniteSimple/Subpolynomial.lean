import Vtlean.FiniteSimple.Diameter
import Vtlean.NonVN.WordForms

/-!
# A uniform subpolynomial diameter bound

The order threshold depends only on the requested exponent.
The main logarithmic estimate is the sharper quantitative statement.
-/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Vtlean.FiniteSimple
universe u
variable {G : Type u} [Group G]

/-- An elementary comparison with a fourth root. -/
theorem ell_sq_le {z : ℝ} (hz : 1 ≤ z) : (ell z)^2 ≤ 64 * √(√z) := by
  have h := log_power_estimate hz (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  linarith only [h]

theorem ell_bound {z C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (hz : max 1 ((64*C/ε)^4) ≤ z) :
    C * √z * (ell z)^2 ≤ z * ε := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp hz
  have hz0 := zero_le_one.trans h1
  have h : 64*C ≤ √(√z)*ε := by
    apply (div_le_iff₀ he).mp
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rwa [← pow_mul]
  calc
    _ ≤ C * √z * (64 * √(√z)) :=
      mul_le_mul_of_nonneg_left (ell_sq_le h1) (by positivity)
    _ = (64*C) * (√z * √(√z)) := by ring
    _ ≤ (√(√z)*ε) * (√z * √(√z)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (√(√z))^2 * √z * ε := by ring
    _ = _ := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt hz0]

/-- The order threshold is given explicitly on the logarithmic scale. -/
theorem diameter_subpolynomial_at {ε : ℝ} (he : 0 < ε)
    [Finite G] [IsSimpleGroup G] (hna : ¬ IsMulCommutative G)
    {S : Finset G} (hs : Subgroup.closure (S : Set G) = ⊤)
    (hz : max 1 ((64 * exp 4500000 / ε)^4) ≤ log (Nat.card G : ℝ)) :
    ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤ (Nat.card G : ℝ) ^ ε := by
  have hp : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  rw [Real.rpow_def_of_pos hp]
  apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (diam_pos hs))).mp
  exact (diameter_explicit hna hs).trans (ell_bound (exp_pos _).le he hz)

/-- Uniform in the group and the finite generating set. -/
theorem diameter_subpolynomial (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → N ≤ Nat.card G →
      ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
        ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤ (Nat.card G : ℝ) ^ ε := by
  let t := max 1 ((64 * exp 4500000 / ε)^4)
  refine ⟨⌈exp t⌉₊, ?_⟩
  intro G _ _ _ hna hN S hs
  apply diameter_subpolynomial_at he hna hs
  exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr Nat.card_pos)).mpr
    ((Nat.le_ceil (exp t)).trans (Nat.cast_le.mpr hN))

end Vtlean.FiniteSimple
