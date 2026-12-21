/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandScattered
public import PowerGap.BulkMass
public import PowerGap.BulkCycle
public import PowerGap.BulkScatter

/-! The positive half of the paired sum on the first subspace. -/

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

variable {Y₀ : Rot P} {Y₁ : Rot Pᗮ} {N : ℕ}

theorem upper_mass [Nontrivial E] (a : Shadows P.subtypeₗᵢ U Y₀ ε)
    (b : Shadows Pᗮ.subtypeₗᵢ U Y₁ ε) (p : 0 ≤ ε)
    (mp : 0 < m) (mn : m < N) (e : 0 ≤ ρ) (j : ρ ≤ 1) (tiny : (N:ℝ)*ρ^m ≤ 1/8)
    (cost : (m:ℝ)^2*ε ≤ 1) (k : ℕ) :
    (∑ i, Bulk.lens m (phase (angleValues Y₀ i) * ρ * Disc.phase N k)) ≤
      8*dR E + 4*dR E*Bulk.excess (Disc.signal m U (ρ*Disc.phase N k)) := by
  have g := Bulk.cycle_grid (mp.trans mn)
  have y : ‖(ρ:ℂ)*Disc.phase N k‖ ≤ 1 := by
    rw [norm_mul,g.unit,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
    exact j
  refine le_trans ?_ (paired_mass a b p y cost)
  simp only [← mul_assoc]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun i _ =>
    (g.density mp mn (doubled_unit Y₁ i) e j tiny k).1))
  exact overlap_rows univ (fun i => Bulk.lens m (doubled Y₀ i * ρ * Disc.phase N k))
    (fun i => (g.density mp mn (doubled_unit Y₀ i) e j tiny k).1)

theorem width_fit {s t w : ℝ} {D : ℕ} (l : |s| ≤ 1) (r : |t| ≤ 1)
    (f : 4096*(N:ℝ)^4*w ≤ (D:ℝ)^2) (cl : |s-t| ≤ w) :
    (N:ℝ)^2 * ‖phase s - phase t‖ ≤ (D:ℝ)/32 := by
  have k := mul_le_mul_of_nonneg_left ((phase_distance l r).trans
    (mul_le_mul_of_nonneg_left cl (by norm_num))) (show 0 ≤ (N:ℝ)^4 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [k,f]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
