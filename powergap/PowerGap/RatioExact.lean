/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioGeometric
public import PowerGap.ExactPacking

/-! The relative short series at the same rational endpoint as the absolute short series, uniformly for all smaller positive exponents. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

set_option exponentiation.threshold 4000000000 in
theorem relative_series :
    ∃ c > 0, ∀ᶠ R : ℝ in atTop, Uniform endpoint c R :=
  relative_of_rotation (A := 58260000) (B := 27188000) (h := 27188000) (T := startParam)
    (by decide) (by decide) (by decide) (by decide) (le_trans (by decide) startParam_large)
    packing_exact (by norm_num)

end BGT.Gap.Power.Ratio
