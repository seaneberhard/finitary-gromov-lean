/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreRows
public import PowerGap.WeightedFrame

/-! First retain a common projection on a direction, then choose an anchor with many positive pairings. The common projection still controls every smaller cell. -/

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

theorem projection_row (ne : s.Nonempty) (pos : 0 < N)
    (norm : ∀ i ∈ s, ‖x i‖ = 1)
    (avg : (𝔼 i ∈ s, ⟪x i,v⟫) = ‖v‖^2)
    (eps : (N:ℝ)⁻¹ ≤ ‖v‖^2/8) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*(N*u.card) ∧
      ∀ j ∈ u, ‖v‖^2/2 ≤ ⟪x j,v⟫ ∧ ‖v‖^2/8 ≤ ⟪x i,x j⟫ := by
  have len : ‖v‖^2 ≤ ‖v‖ := by
    rw [← avg]
    refine expect_le ne (fun i hi => (real_inner_le_norm (x i) v).trans_eq ?_)
    rw [norm i hi,one_mul]
  have small (i : I) (hi : i ∈ s) : ⟪x i,v⟫ ≤ 1 := by
    have h := real_inner_le_norm (x i) v
    rw [norm i hi,one_mul] at h
    nlinarith only [len,h]
  have bound : ‖v‖^2/2+(N:ℝ)⁻¹ ≤ 𝔼 i ∈ s, ⟪x i,v⟫ := by
    rw [avg]
    linarith only [eps,sq_nonneg ‖v‖]
  obtain ⟨w,sub,n,c,q⟩ := positive_fraction ne pos (by positivity) small bound
  have h := projected_mean x (fun _ => (1:ℝ)) v w q
  simp only [real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one,sum_const,nsmul_eq_mul] at h
  have t : ‖v‖^2/8*2*(w.card:ℝ)^2 ≤ ∑ i ∈ w, ∑ j ∈ w, ⟪x i,x j⟫ := by
    linarith only [h]
  have small' (i : I) (hi : i ∈ w) (j : I) (hj : j ∈ w) : ⟪x i,x j⟫ ≤ 1 := by
    exact (real_inner_le_norm _ _).trans_eq (by rw [norm _ (sub hi),norm _ (sub hj),one_mul])
  obtain ⟨i,hi,u,su,hu,k,p⟩ := many_projections n pos (by positivity) small' t eps
  exact ⟨i,sub hi,u,su.trans sub,hu,c.trans (Nat.mul_le_mul_left _ k),
    fun j hj => ⟨q j (su hj),p j hj⟩⟩

end Sketch
end BGT.Gap.Power.Rotations
