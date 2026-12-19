/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramColours

/-! Operator norms of pair matrices when restricted to selected axes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem parse_energy (b : OrthonormalBasis D ℝ E) (x : E) :
    energy (fun i => ⟪x,b i⟫) = ‖x‖^2 := b.sum_sq_inner_left _

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem synth_energy (b : OrthonormalBasis D ℝ E) (x : D → ℝ) :
    ‖∑ i, x i • b i‖^2 = energy x := by
  classical
  rw [← parse_energy b]
  simp [energy,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

omit [DecidableEq D] in
theorem colour_cost (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (x : D → ℝ) :
    energy (fun i => ∑ j, colours b J K v i j * x j) ≤
      (finrank ℝ E:ℝ)⁻¹*energy x := by
  let A := mat (unitTensor J K v)
  let z := ∑ j, x j • b j
  have w (i : D) : (∑ j, colours b J K v i j*x j) = ⟪A z,b i⟫ := by
    simp only [z,map_sum,map_smul,sum_inner,real_inner_smul_left,colours,A,mul_comm]
  simp_rw [w]
  rw [parse_energy,le_inv_mul_iff₀ (by positivity),← synth_energy b]
  have a : √(finrank ℝ E:ℝ)*‖A z‖ ≤ ‖z‖ :=
    (mul_le_mul_of_nonneg_left (A.le_opNorm z) (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) (unit_flat s v))
  have u := pow_le_pow_left₀ (by positivity) a 2
  rwa [mul_pow,Real.sq_sqrt (by positivity)] at u

theorem gate_bound (q : Finset D) (x : D → ℝ) :
    energy (fun i => gate q i*x i) ≤ energy x := by
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ∈ q <;> simp [gate,h,sq_nonneg]

theorem clip_cost (b : OrthonormalBasis D ℝ E) (s : ScalarList J K)
    (pos : 0 < finrank ℝ E) (v : UnitIndex J K) (q : Finset D) (x : D → ℝ) :
    energy (fun i => ∑ j, clipped q (colours b J K v) i j * x j) ≤
      (finrank ℝ E:ℝ)⁻¹*energy x := by
  have w (i) : (∑ j, clipped q (colours b J K v) i j*x j) =
      gate q i * ∑ j, colours b J K v i j * (gate q j*x j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold clipped; ring
  simp_rw [w]
  exact (gate_bound _ _).trans ((colour_cost b s pos _ _).trans
    (mul_le_mul_of_nonneg_left (gate_bound _ _) (by positivity)))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
