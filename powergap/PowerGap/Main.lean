/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Upgrade

/-! The strongest common logarithmic exponent established here.
The reductions for larger values keep the packing estimate as an
explicit hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u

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
