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

set_option exponentiation.threshold 25000000

theorem recursive_pack : RecursiveStep divisorBase :=
  pack_ready le_rfl (fun u _ => exclude_ready u)

/-- Lower starting parameter for the final dimension reduction. -/
def startParam : ℕ := divisorBase^3000001

theorem startParam_large : 6000001 ≤ startParam :=
  divisorBase_start.trans (Nat.le_self_pow (by decide : 3000001 ≠ 0) _)

theorem packing_exact (t : ℕ) (ht : startParam ≤ t) :
    RotationPacking (2^(t^1900000)) (t^3000000) (2^(t^(3000000+1900000))) :=
  recursive_pack.rotation divisorBase_three ht

/-- The recursive estimate admits arbitrary centers and a larger cardinality scale. -/
theorem covered_products_exact {t u : ℕ} (ht : startParam ≤ t) (tu : t ≤ u) :
    CoveredProducts (2^(t^1899998)) (t^3000000) (2^(u^4900000)) (u^4900004) :=
  fun {_} _ _ _ _ W B => recursive_pack.wide (lt_of_lt_of_le (by decide) divisorBase_three) ht tu W B

/-- The rational endpoint. -/
def endpoint : ℝ := 1 + (3000000:ℝ)/1900000

theorem endpoint_gt : 2 < endpoint := by norm_num [endpoint]

theorem endpoint_eq : endpoint = 2 + 11/19 := by norm_num [endpoint]

theorem endpoint_improves : 2 + 9/16 < endpoint := by norm_num [endpoint]

theorem level_start_exists : ∃ x : ℕ, x = startParam^3000000 := ⟨_,rfl⟩

def levelStart : ℕ := Classical.choose level_start_exists

theorem level_start_eq : levelStart = startParam^3000000 :=
  Classical.choose_spec level_start_exists

/-- A dimension multiplier ensuring the least rounding parameter is large enough. -/
def initialDim : ℕ := 2000000000 + levelStart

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
  have h := Fractional.levels (E := 1900000) (D := 3000000) (H := 1900000)
    (T := startParam) (N := initialDim) (by decide) (by decide) (by decide) (by decide)
    startParam_large (level_start_eq.symm.le.trans (Nat.le_add_left levelStart 2000000000)) initialDim_large packing_exact
  exact h.certificate initialLevel_large (by positivity) (by norm_num)

end BGT.Gap.Power
