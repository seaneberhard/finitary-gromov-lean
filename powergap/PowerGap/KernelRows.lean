/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeightedFrame
public import PowerGap.ScoreRows

/-! A positive density of useful column indices for at least one row. The reciprocal loss pays both for subtracting the trace threshold and for the dimension of the test vectors. -/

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

theorem row_total [FiniteDimensional ℝ F] (x : I → E) (g : I → F)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (unit : ∀ i ∈ s, ‖g i‖ = 1)
    (margin : r+2*(N:ℝ)⁻¹*finrank ℝ F ≤ ‖v‖^2/4) :
    2*(N:ℝ)⁻¹*(s.card:ℝ)^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, (⟪x i,x j⟫-r)*⟪g i,g j⟫^2 := by
  have h := projected_mean x g v s dir
  have c := mul_le_mul_of_nonneg_right margin
    (show 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2 from
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [sub_mul,sum_sub_distrib,← Finset.mul_sum]
  have z := mul_le_mul_of_nonneg_left (frame_rank g s unit)
    (show 0 ≤ 2*(N:ℝ)⁻¹ by positivity)
  linarith only [c,h,z]

theorem kernel_rows [FiniteDimensional ℝ F] (ne : s.Nonempty) (pos : 0 < N)
    (rp : 0 ≤ r) (x : I → E) (g : I → F)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (norm : ∀ i ∈ s, ‖x i‖ = 1) (unit : ∀ i ∈ s, ‖g i‖ = 1)
    (margin : r+2*(N:ℝ)⁻¹*finrank ℝ F ≤ ‖v‖^2/4) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧
      ∀ j ∈ u, r ≤ ⟪x i,x j⟫ ∧ (N:ℝ)⁻¹ ≤ ⟪g i,g j⟫^2 := by
  let f := fun i j => (⟪x i,x j⟫-r)*⟪g i,g j⟫^2
  obtain ⟨i,hi,h⟩ := rich_row ne _ f (row_total x g dir unit margin)
  have up (j : I) (hj : j ∈ s) : f i j ≤ ⟪g i,g j⟫^2 := by
    have k := real_inner_le_norm (x i) (x j)
    rw [norm i hi,norm j hj,one_mul] at k
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  have small (j : I) (hj : j ∈ s) : f i j ≤ 1 := by
    have k := abs_real_inner_le_norm (g i) (g j)
    rw [unit i hi,unit j hj,one_mul] at k
    refine (up j hj).trans ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) k
  rw [two_mul] at h
  obtain ⟨u,sub,n,c,q⟩ := positive_fraction ne pos (by positivity) small h
  refine ⟨i,hi,u,sub,n,c,fun j hj => ⟨?_,(q j hj).trans (up j (sub hj))⟩⟩
  by_contra! z
  have a : f i j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.le) (sq_nonneg _)
  exact (inv_pos.mpr (Nat.cast_pos.mpr pos : (0:ℝ) < N)).not_ge ((q j hj).trans a)

end Sketch
end BGT.Gap.Power.Rotations
