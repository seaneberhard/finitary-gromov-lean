/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DimensionTransfer
public import PowerGap.OrbitExclusion

/-! The packing bound at every integer t above divisorBase. Keeping the rounding constants explicit will give an explicit growth coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Rotations Rotations.Sketch

theorem exclude_ready (t : ℕ) : ¬ ReadyBlock t := fun b =>
  no_design t (design_block b)

set_option exponentiation.threshold 600000 in
theorem packing_exact (t : ℕ) (ht : divisorBase ≤ t) :
    RotationPacking (2^(t^200850)) (t^300000) (2^(t^(300000+200850))) :=
  rank_upgrade (divisorBase_start.trans ht) fun u tu =>
    no_ready (divisorBase_start.trans (ht.trans tu)) (ht.trans tu) (exclude_ready u)

/-- The one-step estimate admits arbitrary centers. Both the ambient dimension and the
word length are controlled by the original scale, even when the cardinality scale grows. -/
theorem covered_products_exact {t u : ℕ} (ht : divisorBase ≤ t) (tu : t ≤ u) :
    CoveredProducts (2^(t^200849)) (t^300000) (2^(u^500850)) (u^500854) :=
  rank_scale (divisorBase_start.trans ht) tu
    (no_ready (divisorBase_start.trans (ht.trans tu)) (ht.trans tu) (exclude_ready u))

/-- The rational endpoint. -/
def endpoint : ℝ := 1 + (300000:ℝ)/200850

theorem endpoint_gt : 2 < endpoint := by norm_num [endpoint]

theorem endpoint_eq : endpoint = 2 + 661/1339 := by norm_num [endpoint]

theorem endpoint_improves : 2 + 329/671 < endpoint := by norm_num [endpoint]

/-- A dimension multiplier ensuring the least rounding parameter is large enough. -/
def initialDim : ℕ := 2000000000 + divisorBase^300000

def initialLevel : ℕ := 4*initialDim^2

theorem initialDim_large : 2000000000 ≤ initialDim :=
  Nat.le_add_right _ _

theorem four_square_large {n : ℕ} (h : 2000000000 ≤ n) : 100 ≤ 4*n^2 := by
  have a := Nat.le_self_pow (by decide : 2 ≠ 0) n
  omega

theorem initialLevel_large : 100 ≤ initialLevel :=
  four_square_large initialDim_large

def commonCoefficient : ℝ := coefficient initialLevel endpoint

theorem commonCoefficient_small : commonCoefficient < 1/2 :=
  (coefficient_small initialLevel_large
    (by linarith only [endpoint_gt] : 1 ≤ endpoint)).trans_lt (by norm_num)

universe u

theorem endpoint_certificate : Certificate.{u} endpoint commonCoefficient := by
  have h := Fractional.levels (E := 200850) (D := 300000) (H := 200850)
    (T := divisorBase) (N := initialDim) (by decide) (by decide) (by decide) (by decide)
    divisorBase_start (Nat.le_add_left _ _) initialDim_large packing_exact
  exact h.certificate initialLevel_large (by positivity) (by norm_num)

end BGT.Gap.Power
