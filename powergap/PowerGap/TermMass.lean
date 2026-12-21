/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandScattered

/-! The dimension left outside the regular summands, measured by the second moment. -/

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
  [FiniteDimensional ℝ E] [Nontrivial E] {U : Rot E}
  {P : Submodule ℝ E} {δ ε w : ℝ} {m k d : ℕ}

namespace Spectrum
variable {Y₀ : Rot P}

theorem shadows_thin (sh : Shadows P.subtypeₗᵢ U Y₀ ε)
    (nn : 0 ≤ ε) (light : Disc.Light k U)
    (small : dR P*(k*ε+k*ε) + dR Pᗮ ≤ δ) (dim : (k:ℝ)*δ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*(finrank ℝ E)^2 < d*m*k) :
    Scattered (angleValues Y₀) w d m := by
  intro A large
  by_contra! bad
  have f := (overlap_many Y₀ A cost (fun i hi => (bad i hi).le)).trans
    (mul_le_mul_of_nonneg_left (shadows_pairs sh nn light small dim) (by norm_num : (0:ℝ) ≤ 4))
  have g : (d:ℝ) ≤ 4*A.card := by exact_mod_cast large
  have h : 384*(dR E)^2 < (d:ℝ)*m*k := by unfold dR; exact_mod_cast cover
  have r : 0 < k := by by_contra! z; simp [show k = 0 by omega] at cover
  have j := mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr r)
  linarith only [j,f,mul_le_mul_of_nonneg_right g
    (by positivity : 0 ≤ m*((k:ℝ)/2)^2)]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
