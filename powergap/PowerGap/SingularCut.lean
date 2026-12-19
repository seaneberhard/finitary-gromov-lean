/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AngleCluster
public import PowerGap.NormalizedFrame

/-! Right singular projection from a trace bound, with the exact tradeoff between operator error and dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

theorem tail_op (p : 0 ≤ ε) (a : ‖adjoint X*X*Pᗮ.starProjection‖ ≤ ε^2) :
    ‖X*Pᗮ.starProjection‖ ≤ ε := by
  apply le_of_sq_le_sq _ p
  rw [← norm_gram,transpose_mul,proj_adj,← mul_assoc,mul_assoc Pᗮ.starProjection,
    mul_assoc Pᗮ.starProjection]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) Pᗮ.starProjection_norm_le).trans a)

theorem singular_cut (X : E →L[ℝ] E) (p : 0 ≤ ε) :
    ∃ P : Submodule ℝ E, dR P*ε^2 ≤ realTr (adjoint X*X) ∧
      ‖X*Pᗮ.starProjection‖ ≤ ε := by
  classical
  obtain ⟨b,a,h,n⟩ := gram_diagonal (Y := X)
  let r := univ.filter (fun i => ε^2 < a i)
  refine ⟨axis b r,?_,tail_op p ?_⟩
  · rw [dR,axis_rank,realTr_basis b,← nsmul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ i ∈ r, a i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, a i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => n i)
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [h.eval,real_inner_smul_left,real_inner_self_eq_norm_sq,
          Orthonormal.norm_eq_one b.orthonormal,one_pow,mul_one]
  apply diagonal_bound b b _ (fun i => if i ∈ r then 0 else a i) _ (sq_nonneg _)
  · intro i
    split
    · exact ⟨le_rfl,sq_nonneg _⟩
    next u => exact ⟨n i,le_of_not_gt fun k => u (mem_filter.mpr ⟨mem_univ _,k⟩)⟩
  intro i
  change (adjoint X*X) ((axis b r)ᗮ.starProjection (b i)) = _
  rw [starProjection_orthogonal_val,axis_proj,map_sub,map_smul,h.eval]
  split <;> simp

theorem small_singular {k : ℕ} (p : 0 < ε)
    (r : realTr (adjoint X*X) ≤ (k:ℝ)*ε^2) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ k ∧ ‖X*Pᗮ.starProjection‖ ≤ ε := by
  obtain ⟨P,h,b⟩ := singular_cut X p.le
  have a := le_of_mul_le_mul_right (h.trans r) (pow_pos p 2)
  unfold dR at a
  exact ⟨P,by exact_mod_cast a,b⟩

end Sketch
end BGT.Gap.Power.Rotations
