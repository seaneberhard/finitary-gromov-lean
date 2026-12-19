/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramControl
public import PowerGap.ScreenedPiece

/-! Projected reduced purities in real coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

abbrev Vacant (s : Finset I) := {i // i ∉ s}

def layout (s : Finset I) (T : (I → D) → ℝ) (x : s → D) (y : Vacant s → D) : ℝ :=
  T ((splitSet s D).symm (x,y))

def mask (q : Finset D) (x : A → D) := ∏ i, gate q (x i)

def table (q : Finset D) (s : Finset I) (T : (I → D) → ℝ)
    (x : s → D) (y : Vacant s → D) := mask q x * layout s T x y

def pureCut (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) := mass (table q s T)

omit [Fintype D] in
theorem mask_abs (q : Finset D) (x : A → D) : |mask q x| ≤ 1 := by
  unfold mask
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by
    unfold gate; split <;> norm_num)

omit [DecidableEq D] in
theorem area_layout (s : Finset I) (T : (I → D) → ℝ) :
    area (layout s T) = energy T := by
  rw [← gram_area]
  exact energy_equiv (splitSet s D).symm _ _ fun _ => rfl

theorem table_area (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    area (table q s T) ≤ energy T :=
  (scale_area (layout s T) (mask q) (mask_abs q)).trans_eq (area_layout _ _)

theorem cut_energy (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    pureCut q s T ≤ (energy T)^2 :=
  (mass_le (table q s T)).trans (pow_le_pow_left₀ (ap _) (table_area q s T) _)

theorem cut_small (q : Finset D) (s : Finset I) (h : energy T ≤ 1) :
    pureCut q s T ≤ 1 :=
  (cut_energy q s T).trans ((pow_le_pow_left₀ (ep _) h 2).trans_eq (one_pow 2))

theorem cut_nonneg (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    0 ≤ pureCut q s T := mp _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
