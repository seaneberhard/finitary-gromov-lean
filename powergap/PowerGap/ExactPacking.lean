/- Lean proofs for the group growth gap, 27 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WideTransfer
public import PowerGap.FrontExact
public import PowerGap.RampExact
public import PowerGap.RampEntry
public import PowerGap.RiseExact
public import PowerGap.RiseEntry
public import PowerGap.StrideExact
public import PowerGap.StrideEntry
public import PowerGap.PairedExact
public import PowerGap.PairedEntry
public import PowerGap.CrossingExact
public import PowerGap.CrossingEntry
public import PowerGap.CadenceExact
public import PowerGap.CadenceEntry
public import PowerGap.FrontCutoff

/-! The improved common endpoint and an explicit absolute growth coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Rotations Rotations.Sketch


set_option exponentiation.threshold 4000000000

def entry (L : ℕ) :=
  ((((((Front.coverStart Pace.Sketch.divisorBase priorParam (2^100000) L)^22)^23)^23)^24)^24)^25

def startParam : ℕ := entry (10^160)

theorem entry_large (L : ℕ) : 2000000000 ≤ entry L :=
  (Front.coverStart_large _ _ _ _).trans ((Nat.le_self_pow (by decide : (22:ℕ) ≠ 0) _).trans
    ((Nat.le_self_pow (by decide : (23:ℕ) ≠ 0) _).trans
      ((Nat.le_self_pow (by decide : (23:ℕ) ≠ 0) _).trans
        ((Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) _).trans
          ((Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) _).trans
            (Nat.le_self_pow (by decide : (25:ℕ) ≠ 0) _))))))

theorem startParam_large : 120000000 ≤ startParam :=
  (by decide : 120000000 ≤ 2000000000).trans (entry_large _)

theorem startParam_wide : 150000000 ≤ startParam :=
  (by decide : 150000000 ≤ 2000000000).trans (entry_large _)

theorem packing_entry {L t : ℕ} (p : 10^160 ≤ L) (a : entry L ≤ t) :
    RotationPacking (2^(t^27188000)) (t^74767000) (2^(t^101955000)) :=
  Front.cadence_rotation_at Front.earlier_exact Front.prior_exact p (le_refl (2^100000)) a

theorem packing_exact (t : ℕ) (ht : startParam ≤ t) :
    RotationPacking (2^(t^27188000)) (t^74767000) (2^(t^(74767000+27188000))) :=
  packing_entry le_rfl ht

/-- The rational endpoint. -/
def endpoint : ℝ := 1 + (74767000:ℝ)/27188000

theorem endpoint_gt : 2 < endpoint := by norm_num [endpoint]

theorem endpoint_eq : endpoint = 15/4 := by norm_num [endpoint]

theorem endpoint_above_three : 3 < endpoint := by norm_num [endpoint]

theorem endpoint_improves : 2 + 2489/2511 < endpoint := by norm_num [endpoint]

theorem endpoint_above_previous : 49/16 < endpoint := by norm_num [endpoint]

theorem endpoint_above_22_7 : 22/7 < endpoint := by norm_num [endpoint]

theorem endpoint_above_16_5 : 16/5 < endpoint := by norm_num [endpoint]

theorem endpoint_above_13_4 : 13/4 < endpoint := by norm_num [endpoint]

theorem endpoint_above_10_3 : 10/3 < endpoint := by norm_num [endpoint]

theorem endpoint_above_31_9 : 31/9 < endpoint := by norm_num [endpoint]

theorem endpoint_above_seven_halves : 7/2 < endpoint := by norm_num [endpoint]

theorem endpoint_above_351_100 : 351/100 < endpoint := by norm_num [endpoint]

theorem endpoint_above_71_20 : 71/20 < endpoint := by norm_num [endpoint]

theorem endpoint_above_18_5 : 18/5 < endpoint := by norm_num [endpoint]

theorem endpoint_above_37_10 : 37/10 < endpoint := by norm_num [endpoint]

theorem level_start_exists : ∃ x : ℕ, x = startParam^74767000 := ⟨_,rfl⟩

def levelStart : ℕ := Classical.choose level_start_exists

theorem level_start_eq : levelStart = startParam^74767000 :=
  Classical.choose_spec level_start_exists

/-- A dimension multiplier ensuring the least rounding parameter is large enough. -/
def initialDim : ℕ := 20000000000000 + levelStart

def initialLevel : ℕ := 4*initialDim^2

theorem initialDim_large : 20000000000000 ≤ initialDim :=
  Nat.le_add_right _ _

theorem four_square_large {n : ℕ} (h : 20000000000000 ≤ n) : 100 ≤ 4*n^2 := by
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
  have h := Fractional.levels_wide (E := 27188000) (D := 74767000) (H := 27188000)
    (T := startParam) (N := initialDim) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide) startParam_wide) (level_start_eq.symm.le.trans (Nat.le_add_left levelStart 20000000000000)) initialDim_large packing_exact
  exact h.certificate_wide initialLevel_large (by positivity) (by norm_num)

end BGT.Gap.Power
