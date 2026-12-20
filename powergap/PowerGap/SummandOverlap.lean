/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandGram
public import PowerGap.SummandDouble
public import PowerGap.SummandPhase

/-! Evaluation of the full overlap sum and the contribution of close pairs of cosine eigenvalues. -/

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
variable {w : ℝ}

def overlapCost (V : Rot E) (k : ℕ) (i j : Labels E) :=
  ‖∑ h ∈ range k, (doubled V i)^h * conj ((doubled V j)^h)‖^2

theorem overlap_total (V : Rot E) (k : ℕ) :
    ∑ i, ∑ j, overlapCost V k i j =
      4 * ∑ i ∈ range k, ∑ j ∈ range k, adCorrelation V i j := by
  change gramMass univ (range k) (fun i j => doubled V i ^ j) = _
  rw [gramSwap]
  simp only [gramMass,doubled_overlap,mul_sum]

theorem overlap_large (V : Rot E) (k : ℕ) (i j : Axis E)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (near : |angleValues V i-angleValues V j| ≤ w) :
    ((k:ℝ)/2)^2 ≤ overlapCost V k (i,true) (j,true) := by
  have a := phase_unit (angleValues_unit V i)
  have b := phase_unit (angleValues_unit V j)
  have h := phase_close (angleValues_unit V i) (angleValues_unit V j) cost near
  rw [← shift b] at h
  have z := sum_lower (unit_mul a b) h
  simp only [overlapCost,doubled,ite_true,map_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) z 2

omit [FiniteDimensional ℝ E] in
theorem overlap_rows (A : Finset (Axis E)) (f : Labels E → ℝ)
    (b : ∀ i, 0 ≤ f i) : ∑ i ∈ A, f (i,true) ≤ ∑ i, f i := by
  let u := fun i : Axis E => (i,true)
  have inj : Set.InjOn u A := fun _ _ _ _ e => congrArg Prod.fst e
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ (A.image u))
    (fun i _ _ => b i)
  rwa [sum_image inj] at h

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
