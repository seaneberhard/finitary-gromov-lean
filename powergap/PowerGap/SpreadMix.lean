/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadRestart

/-! A single law mixes every small relative element of one compression cell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]
variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem spread_columns (C : E →L[ℝ] E) (bound : ∀ y, beam ν B y ≤ a*‖y‖^2) :
    ν.mean (fun V => ‖frame (B*op V⁻¹*C)‖^2) ≤ a*‖frame C‖^2 := by
  apply le_of_mul_le_mul_left _ (dR_pos (E := E))
  rw [← expect_scale,mul_left_comm (dR E) a,← vec_scale]
  let b := stdOrthonormalBasis ℝ E
  simp_rw [← vec_scale,vec_norm b]
  rw [expect_sum,mul_sum]
  exact sum_le_sum fun i _ => bound (C (b i))

omit [Nontrivial E] in
theorem mix_reverse (X Y V : Rot E) :
    ‖frame ((op X-1)*op V⁻¹*(op Y⁻¹-1))‖^2 = tau (defect Y*spun (defect X) V) := by
  rw [← step_identity Y X V⁻¹]
  simp only [spun,adj_op_inv,inv_inv]
  rw [← mul_assoc (defect X),← mul_assoc (defect X),
    mul_assoc (defect X*op V⁻¹),tau_comm (defect X*op V⁻¹)]
  simp only [mul_assoc]

theorem spread_step (bound : ∀ y, beam ν (twin U W) y ≤ a*‖y‖^2) (le : a ≤ r) :
    StepMix ν r (U⁻¹ * W) := by
  intro Y
  have m := spread_columns (op Y⁻¹-1) bound
  simp only [twin,smul_mul_assoc,step_half,mix_reverse,expect_scale] at m
  rw [frame_square,defect_right,defect_inv,defect_trace] at m
  linarith only [m,mul_le_mul_of_nonneg_right le (sq_nonneg ‖vector Y‖),sq_nonneg r]

theorem SpreadData.mixing [DecidableEq (Rot E)] (r : SpreadData law μ H P δ θ)
    (one : 1 ∈ H) (short : μ.Short H q) (i : ℕ) (tiny : (1-θ)^i ≤ δ) :
    ∃ ν : Law E, ν.Short H (i*(q+1)) ∧ ∀ U ∈ H, ∀ W ∈ H,
      RecordedPair P U W δ → ∀ b, ‖vector (U⁻¹ * W)‖^2 + 4*δ ≤ b → StepMix ν b (U⁻¹ * W) := by
  obtain ⟨ν,k,h⟩ := r.iterate one short i
  refine ⟨ν,k,?_⟩
  intro U u W w pair b le
  refine spread_step (h U u W w pair) ?_
  rw [spreadRate,twin,step_half,← vector_eq]
  linarith only [le,sq_nonneg ‖vector (U⁻¹ * W)‖,tiny,r.dp]
end Sampling

end Sketch
end BGT.Gap.Power.Rotations
