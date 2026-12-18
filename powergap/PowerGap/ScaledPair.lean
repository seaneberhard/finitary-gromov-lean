/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairBudget

/-! The pair estimate needs only the ratio of the dimension cap to the actual dimension. Pay the exceptional rank against the cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

end Sketch

set_option exponentiation.threshold 1200000
variable {t d : ℕ} {β : ℝ}

def dimensionFactor (t d : ℕ) : ℝ := (↑(t^300000:ℕ):ℝ)/d

theorem factor_lower (big : 600001 ≤ t) (lo : t^236998 ≤ d) (hi : d ≤ t^300000) :
    1 ≤ dimensionFactor t d := by
  have tp : 1 ≤ t := by omega
  have p : 0 < (d:ℝ) := by exact_mod_cast (by positivity : 0 < t^236998).trans_le lo
  exact (one_le_div p).mpr (Nat.cast_le.mpr hi)

theorem scaled_pair_loss (big : 600001 ≤ t) (lo : t^236998 ≤ d) (hi : d ≤ t^300000)
    (flat : (d:ℝ)*β^2 ≤ 10) :
    4*(√(↑(8*t^149955:ℕ):ℝ)*β) ≤ rootThreshold t*√(dimensionFactor t d)/2 := by
  have tp : 1 ≤ t := by omega
  have p : 0 < (d:ℝ) := by exact_mod_cast (by positivity : 0 < t^236998).trans_le lo
  have cp := zero_lt_one.trans_le (factor_lower big lo hi)
  have r := Real.sqrt_pos.mpr cp
  have scaled : (↑(t^300000:ℕ):ℝ)*(β/√(dimensionFactor t d))^2 ≤ 10 := by
    rw [div_pow,Real.sq_sqrt cp.le,dimensionFactor]
    refine le_trans (le_of_eq ?_) flat
    field_simp
  have w := pair_loss big (d := t^300000) le_rfl scaled
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ r] at w
  exact w.trans_eq (by ring)

theorem scaled_threshold_root (big : 600001 ≤ t) {c : ℝ} (cp : 1 ≤ c) :
    threshold t ≤ rootThreshold t*√c := by
  apply (rootThreshold_fit big).trans
  refine le_mul_of_one_le_right ((threshold_pos big).le.trans (rootThreshold_fit big)) ?_
  simpa using Real.sqrt_le_sqrt cp

namespace Sketch

end Sketch
end BGT.Gap.Power.Rotations
