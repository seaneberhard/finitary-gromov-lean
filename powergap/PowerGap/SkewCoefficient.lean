/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewMass

/-! Compute the matrix obtained by weighting each skew generator by its inserted trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem trace_unit_adjoint (M : E →L[ℝ] E) :
    ∑ i, ∑ j, realTr (M * rankOne ℝ (b i) (b j)) • rankOne ℝ (b i) (b j) =
      adjoint M := by
  have a := transpose_units b M
  simp only [rank_sandwich] at a
  simpa only [mul_rank,realTr_rank] using a

theorem trace_unit_direct (M : E →L[ℝ] E) :
    ∑ i, ∑ j, realTr (M * rankOne ℝ (b j) (b i)) • rankOne ℝ (b i) (b j) = M := by
  have a := trace_unit_adjoint b (adjoint M)
  simpa only [mul_rank,realTr_rank,adjoint_inner_right,real_inner_comm (M _),
    adjoint_adjoint] using a

theorem trace_cross_vector (M : E →L[ℝ] E) :
    ∑ i, ∑ j, realTr (M * crossGen (b i) (b j)) • crossGen (b i) (b j) =
      (1/2:ℝ) • (adjoint M - M) := by
  have a := sum_comm.trans (trace_unit_adjoint b M)
  have d := sum_comm.trans (trace_unit_direct b M)
  have v (A B : E →L[ℝ] E) :
      realTr (M * ((1/2:ℝ) • (A-B))) • ((1/2:ℝ) • (A-B)) =
        (1/4:ℝ) • ((realTr (M*A) • A-realTr (M*A) • B)-
          (realTr (M*B) • A-realTr (M*B) • B)) := by
    rw [mul_smul_comm,mul_sub,map_smul,map_sub,smul_eq_mul]
    module
  simp only [crossGen,v,sum_sub_distrib,← Finset.smul_sum,trace_unit_adjoint,
    trace_unit_direct,a,d]
  module

theorem trace_cross_thin [Nontrivial E] (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    Thin (∑ i, ∑ j, tau (X*crossGen (b i) (b j)*Y) • crossGen (b i) (b j)) (dR E)⁻¹ := by
  simp_rw [tau_comm (_ * _) Y,← mul_assoc Y X,tau_eq,mul_smul,← Finset.smul_sum,trace_cross_vector]
  have a : Thin (Y*X) 1 := fun _ h => trace_small h (mul_small y x)
  have z := ((a.adj.sub a).scale (1/2)).scale (dR E)⁻¹
  rw [abs_of_pos (inv_pos.mpr dR_pos),abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at z
  norm_num at z
  exact z

end Sketch
end BGT.Gap.Power.Rotations
