/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.StrideExact
public import PowerGap.PairedPacking
public import PowerGap.PairedUpgrade
public import PowerGap.PairedPrior

/-! Pass the preceding estimate to the argument with two averaging windows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

theorem paired_cover_unconditional :
    ∃ T : ℕ, 2000000000 ≤ T ∧ ∀ t ≥ T, PairedCover t := by
  obtain ⟨Q,prior⟩ := refined_output
  exact paired_above earlier_exact prior (le_refl (2^100000))

theorem paired_output : ∃ Q, Prior Q 1153847 4153870 := by
  obtain ⟨T,big,p⟩ := paired_cover_unconditional
  exact ⟨T^24,paired_prior big p⟩

theorem paired_rotation :
    ∃ T : ℕ, 120000000 ≤ T ∧ ∀ t ≥ T,
      RotationPacking (2^(t^27188000)) (t^70688800) (2^(t^97876800)) :=
  rotation_of_paired_cover paired_cover_unconditional

end Front
end BGT.Gap.Power.Rotations
