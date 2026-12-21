/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkUpper

/-! Simultaneous bounds for typical multiplicity and for the size of the exceptional set. -/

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

variable {Y₀ : Rot P} {Y₁ : Rot Pᗮ} {N D L M : ℕ} {w : ℝ}

theorem strong_scattered [Nontrivial E] (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (light : Disc.Strong N M L U) (mp : 0 < M)
    (cost : (N:ℝ)^2*ε ≤ 1) (width : 4096*(N:ℝ)^4*w ≤ (M:ℝ)^2)
    (cover : 1024*finrank ℝ E < r*M)
    (lost : 1024*finrank ℝ E*L < D*M) :
    Scattered (angleValues Y₀) w D r := by
  obtain ⟨_,m,fit,extra,ρ,e,j,half,tiny,g⟩ := light
  have np : 0 < N := by omega
  have z : (m:ℝ)^2*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (by omega : m ≤ N)) _) p).trans cost
  have c : 1024*dR E < (r:ℝ)*M := by unfold dR; exact_mod_cast cover
  have f : 1024*dR E*L < (D:ℝ)*M := by unfold dR; exact_mod_cast lost
  intro A large
  exact Bulk.scatter (b := around (angleValues Y₀) w)
    (Y := fun i => phase (angleValues Y₀ i)) (Bulk.cycle_grid np) extra mp fit e j half tiny
    (dR_nonneg _) (fun i => phase_unit (angleValues_unit Y₀ i))
    (fun _ _ h => width_fit (angleValues_unit _ _) (angleValues_unit _ _) width (mem_filter.mp h).2)
    c (lt_of_le_of_lt (mul_le_mul_of_nonneg_left g (mul_nonneg (by norm_num) (dR_nonneg _))) f)
    (fun _ => Bulk.excess_nonneg _) (fun k _ => upper_mass a b p (mp.trans_le fit) (by omega)
      e j tiny z k) A large

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
