/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ExactPacking
public import PowerGap.RatioCertified
public import PowerGap.RatioDiameterConsequences

/-! The common rational endpoint and all positive exponents below it.
The absolute bounds have an explicit coefficient. The relative bounds use
one separate positive coefficient throughout the same exponent range. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u

/-- The common short series and both growth bounds at the rational endpoint. -/
theorem certified_endpoint :
    Certificate.{u} (1 + (74767000:ℝ)/27188000) commonCoefficient :=
  endpoint_certificate

/-- The full range, with a single explicit coefficient independent of α. -/
theorem certified_upto {α : ℝ} (ha : 0 < α) (le : α ≤ endpoint) :
    Certificate.{u} α commonCoefficient :=
  endpoint_certificate.lower commonCoefficient_small ha le

/-- Diameter for the undirected Cayley graph at the endpoint. -/
theorem endpoint_diameter {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬IsMulCommutative G) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
      (log (Nat.card G:ℝ) / commonCoefficient)^(1/endpoint) :=
  endpoint_certificate.diameter (by linarith only [endpoint_gt]) A top na

/-- The relative short series, power rank, local orders and both relative
growth bounds. The coefficient is chosen independently of the exponent,
marking and group. See RatioComplete and RatioBetween for the ranges. -/
theorem certified_relative_endpoint :
    Ratio.CompleteCertificate.{u} (1 + (74767000:ℝ)/27188000) Ratio.relativeCoefficient :=
  Ratio.certified_upto (by linarith only [endpoint_gt]) le_rfl

/-- The same coefficient works throughout the positive interval. -/
theorem certified_relative_upto {α : ℝ} (ha : 0 < α) (le : α ≤ endpoint) :
    Ratio.CompleteCertificate.{u} α Ratio.relativeCoefficient :=
  Ratio.certified_upto ha le

/-- Relative diameter with the original generating set in the denominator. -/
theorem endpoint_relative_diameter {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G)
    (big : 2 < ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ)) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) <
      (log ((Nat.card G:ℝ)/A.card) / Ratio.relativeCoefficient)^(1/endpoint) :=
  certified_relative_endpoint.toRelativeCertificate.diameter_generators
    (by linarith only [endpoint_gt]) A top na big

/-! ## Other transfer results -/

/-- A single absolute coefficient works simultaneously for every positive
exponent up to and including 1 + log 10001 / log 10000. -/
theorem certified_gain_range :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c := by
  obtain ⟨c,h⟩ := gain_of_rotations.{u} Rotations.Sketch.rotation_from_orbits
  exact ⟨c,(h gain (by linarith only [gain_gt]) le_rfl).positive,h⟩

/-- The endpoint short series and both growth inequalities, with no
packing hypothesis. See gain_gt for the strict improvement over 2. -/
theorem certified_gain : ∃ c : ℝ, Certificate.{u} gain c := by
  obtain ⟨c,_,h⟩ := certified_gain_range.{u}
  exact ⟨c,h gain (by linarith only [gain_gt]) le_rfl⟩

/-- The same endpoint gives the corresponding Cayley diameter bound. -/
theorem gain_diameter :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
      (A : Finset G), Subgroup.closure (A:Set G) = ⊤ → ¬ IsMulCommutative G →
        log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
          (log (Nat.card G:ℝ) / c)^(1/gain) := by
  obtain ⟨c,h⟩ := certified_gain.{u}
  exact ⟨c,h.positive,fun A t n => h.diameter (by linarith only [gain_gt]) A t n⟩

/-- At K = 10000 the ordinary one-scale packing bound suffices.
The coefficient follows from the fixed choice of initial level. -/
theorem certified_two : Certificate.{u} 2 (1 / 10^34) := by
  have result := (quadratic_matrix_bound (M := 10^12) le_rfl).certificate
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num) (by norm_num [Real.rpow_two])
  have eq : coefficient (10^12) 2 = 1 / 10^34 := by
    norm_num [coefficient,Real.rpow_two]
  rw [← eq]
  exact result

/-- Every positive exponent up to and including 2, uniformly. -/
theorem certified_range {α : ℝ} (ha : 0 < α) (le : α ≤ 2) :
    Certificate.{u} α (1 / 10^34) := certified_two.lower (by norm_num) ha le

theorem simple_diameter {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤) (na : ¬ IsMulCommutative G) :
    log ((SimpleGraph.mulCayley (A:Set G)).diam:ℝ) ≤
      10^17 * sqrt (log (Nat.card G:ℝ)) := by
  let D := (SimpleGraph.mulCayley (A:Set G)).diam
  have m := log_natCast_nonneg (Nat.card G)
  by_cases z : D = 0
  · change log (D:ℝ) ≤ _
    rw [z,Nat.cast_zero,log_zero]
    positivity
  have pos : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero z)
  have e := (certified_two.simple A top na D pos le_rfl).le.trans (ball_le_order A D)
  rw [rpow_two] at e
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt m]
  linarith only [e]

/-- Conditional reduction for exponent 3. -/
theorem cubic_of_packing {M : ℕ} (high : 100 ≤ M)
    (pack : MatrixBound M (10000^2)) : Certificate.{u} 3 (coefficient M 3) :=
  pack.certificate high (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]; norm_num)

/-- Conditional reduction for exponent 4. -/
theorem quartic_of_packing {M : ℕ} (high : 100 ≤ M)
    (pack : MatrixBound M (10000^3)) : Certificate.{u} 4 (coefficient M 4) :=
  pack.certificate high (by norm_num) le_rfl (by norm_num) le_rfl
    (by rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,rpow_natCast]; norm_num)

end BGT.Gap.Power
