/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreIteration

/-! A nonnegative kernel given by squared inner products preserves a common lower bound on projection. No sign condition is imposed on the original pairings. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem paired_sum (f : I → E) (s : Finset I) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪f i,f j⟫ := by
  simp_rw [← inner_sum]
  rw [← sum_inner,real_inner_self_eq_norm_sq]
  positivity

theorem projected_mean (x : I → E) (g : I → F) (v : E) (s : Finset I)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫) :
    ‖v‖^2/4*(∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2) ≤
      ∑ i ∈ s, ∑ j ∈ s, ⟪x i,x j⟫*⟪g i,g j⟫^2 := by
  let y := fun i => x i - (1/2:ℝ) • v
  let z := fun i => y i ⊗ₜ[ℝ] (g i ⊗ₜ[ℝ] g i)
  have h := paired_sum z s
  simp only [z,inner_tmul,← sq] at h
  apply sub_nonneg.mp
  simp_rw [Finset.mul_sum,← sum_sub_distrib]
  refine h.trans (sum_le_sum fun i hi => sum_le_sum fun j hj => ?_)
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold y
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (x j) v]
  linarith only [dir i hi,dir j hj]

theorem frame_rank [FiniteDimensional ℝ F] (g : I → F) (s : Finset I)
    (unit : ∀ i ∈ s, ‖g i‖ = 1) :
    (s.card:ℝ)^2 ≤ finrank ℝ F * ∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2 := by
  have h := power_rank (stdOrthonormalBasis ℝ F) 1 unit
  simpa only [Sym.card_sym_eq_choose,Fintype.card_fin,Nat.add_sub_cancel,Nat.choose_one_right,mul_one] using h

end Sketch
end BGT.Gap.Power.Rotations
