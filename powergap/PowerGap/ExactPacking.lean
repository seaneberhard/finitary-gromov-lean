/- Lean proofs for the group growth gap, 26 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WideTransfer
public import PowerGap.FrontExact
public import PowerGap.FrontCutoff

/-! The improved common endpoint and an explicit absolute growth coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Rotations Rotations.Sketch


set_option exponentiation.threshold 4000000000

def entry (L : ℕ) :=
  max (max 120000000 Pace.Sketch.divisorBase) (max priorParam (max (2^(2^64)) (2^L)))

def startParam : ℕ := entry (10^160)

theorem startParam_large : 120000000 ≤ startParam :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem packing_entry {L t : ℕ} (p : 10^160 ≤ L) (a : entry L ≤ t) :
    Front.Goal15 t := by
  obtain ⟨l,r⟩ := max_le_iff.mp a
  obtain ⟨b,v⟩ := max_le_iff.mp l
  obtain ⟨y,z⟩ := max_le_iff.mp r
  obtain ⟨f,z⟩ := max_le_iff.mp z
  intro E _ _ _ _ W B
  exact Front.packing_of_prior Front.earlier_exact Front.prior_exact
    (Front.probe_explicit p z) b f y v y W B

theorem packing_exact (t : ℕ) (ht : startParam ≤ t) :
    RotationPacking (2^(t^27188000)) (t^58260000) (2^(t^(58260000+27188000))) :=
  packing_entry le_rfl ht

/-- The rational endpoint. -/
def endpoint : ℝ := 1 + (58260000:ℝ)/27188000

theorem endpoint_gt : 2 < endpoint := by norm_num [endpoint]

theorem endpoint_eq : endpoint = 22/7 := by norm_num [endpoint]

theorem endpoint_above_three : 3 < endpoint := by norm_num [endpoint]

theorem endpoint_improves : 2 + 2489/2511 < endpoint := by norm_num [endpoint]

theorem endpoint_above_previous : 49/16 < endpoint := by norm_num [endpoint]

theorem level_start_exists : ∃ x : ℕ, x = startParam^58260000 := ⟨_,rfl⟩

def levelStart : ℕ := Classical.choose level_start_exists

theorem level_start_eq : levelStart = startParam^58260000 :=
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
  have h := Fractional.levels_wide (E := 27188000) (D := 58260000) (H := 27188000)
    (T := startParam) (N := initialDim) (by decide) (by decide) (by decide) (by decide)
    (le_trans (by decide) startParam_large) (level_start_eq.symm.le.trans (Nat.le_add_left levelStart 20000000000000)) initialDim_large packing_exact
  exact h.certificate_wide initialLevel_large (by positivity) (by norm_num)

end BGT.Gap.Power
