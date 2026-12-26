/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkPolar

/-! The number of neighbours and the exceptional dimension can be chosen independently. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

namespace Spectrum

variable {Y₀ : Rot P} {t κ L₀ i M : ℕ}

/-- The exponent saved in the local multiplicity can approach the whole moment
range. Independently, the exponent saved in the exceptional dimension is
controlled by the actual excess bound in high dimension. -/
theorem independent_scattering [Nontrivial E] (big : 6000001 ≤ t)
    (bound : L₀ ≤ 1200000) (high : 3 ≤ κ) (ceil : finrank ℝ E ≤ t^(i+1))
    (first : r+3 ≤ L₀) (second : M+Disc.excessDegree t (finrank ℝ E) L₀+3 ≤ L₀)
    (h : commError P.starProjection U ≤ (tower t κ)⁻¹)
    (q : (tower t κ)⁻¹ < 1)
    (a : Shadows P.subtypeₗᵢ U Y₀ (4*(tower t κ)⁻¹))
    (light : Disc.AtLevel t L₀ U) :
    Scattered (angleValues Y₀) (invPower t 2600000) (t^(i-M)) (t^(i-r)) := by
  obtain ⟨V,b⟩ := other_polar h q
  obtain ⟨s,c⟩ := scales big bound high
  obtain ⟨y,z⟩ := sizes big ceil first second
  exact strong_scattered a b (by unfold tower; positivity) light
    (pow_pos (by omega) _) s c y z

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
