/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Imaginary

/-! Splitting an almost fixed skew matrix into the summands commuting and anticommuting with a specified imaginary unit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J K Y : E →L[ℝ] E} {s : Finset I} {A : I → Rot E}
  {ε : ℝ}

structure Controlled (s : Finset I) (A : I → Rot E) (Y : E →L[ℝ] E) (ε : ℝ) : Prop where
  bound : ‖Y‖ ≤ 1
  fixed : Fixed s A Y ε

structure SkewPart (s : Finset I) (A : I → Rot E) (Y : E →L[ℝ] E) (ε : ℝ)
    : Prop extends Controlled s A Y ε where
  skew : adjoint Y = -Y

omit [FiniteDimensional ℝ E] in
theorem Controlled.half (y : Controlled s A Y ε) (k : Controlled s A K ε) :
    Controlled s A ((2:ℝ)⁻¹ • (Y+K)) ε :=
  ⟨half_norm y.bound k.bound,y.fixed.half k.fixed⟩

omit [FiniteDimensional ℝ E] in
theorem Controlled.neg (y : Controlled s A Y ε) : Controlled s A (-Y) ε :=
  ⟨(norm_neg _).le.trans y.bound,y.fixed.neg⟩

theorem Controlled.adj (y : Controlled s A Y ε) : Controlled s A (adjoint Y) ε :=
  ⟨(adjoint.norm_map _).le.trans y.bound,fun i hi =>
    (commError_adjoint _ _).le.trans (y.fixed i hi)⟩

theorem Controlled.split (y : Controlled s A Y ε) :
    ∃ T Z, Y = T+Z ∧ Controlled s A T ε ∧ T.toLinearMap.IsSymmetric ∧ SkewPart s A Z ε := by
  refine ⟨_,_,(half_sum Y (adjoint Y)).symm.trans (add_comm _ _),y.half y.adj,symm_half Y,
    y.half y.adj.neg,?_⟩
  rw [map_smulₛₗ,map_add,map_neg,adjoint_adjoint]
  simp [add_comm]

omit [FiniteDimensional ℝ E] in
theorem Controlled.right (y : Controlled s A Y ε) (j : Central s A J) (n : ‖J‖ ≤ 1) :
    Controlled s A (Y*J) ε := by
  refine ⟨(norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) n).trans y.bound),
    fun i hi => ?_⟩
  simpa only [mul_zero,mul_one,zero_add] using
    commError_mul (y.fixed i hi) (j.fixed i hi) y.bound n

omit [FiniteDimensional ℝ E] in
theorem Controlled.left (y : Controlled s A Y ε) (j : Central s A J) (n : ‖J‖ ≤ 1) :
    Controlled s A (J*Y) ε := by
  refine ⟨(norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n).trans y.bound),
    fun i hi => ?_⟩
  simpa only [zero_mul,one_mul,add_zero] using
    commError_mul (j.fixed i hi) (y.fixed i hi) n y.bound

theorem SkewPart.split (y : SkewPart s A Y ε) (j : Imaginary J) (c : Central s A J) :
    ∃ T Z, Y = T+Z ∧ SkewPart s A T ε ∧ T*J = J*T ∧ SkewPart s A Z ε ∧
      Z*J = -(J*Z) ∧
      ∀ K : E →L[ℝ] E, J*K = -(K*J) → Y*K = -(K*Y) → Z*K = -(K*Z) := by
  let H := J*Y*J
  have hh : Controlled s A H ε :=
    (y.toControlled.left c j.norm).right c j.norm
  have skew : adjoint H = -H := by
    rw [show H = J*Y*J by rfl,transpose_mul,transpose_mul,j.skew,y.skew,
      neg_mul_neg,neg_mul,mul_assoc]
  have l : J*H = -(Y*J) := by
    unfold H
    rw [← mul_assoc,← mul_assoc,j.square,neg_one_mul,neg_mul]
  have r : H*J = -(J*Y) := by
    unfold H
    rw [mul_assoc,j.square,mul_neg_one]
  refine ⟨_,_,(half_sum Y H).symm,⟨y.toControlled.half hh.neg,skew_half y.skew ?_⟩,
    ?_,⟨y.toControlled.half hh,skew_half y.skew skew⟩,?_,?_⟩
  · rw [map_neg,skew]
  · rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,neg_mul,mul_neg,r,l,neg_neg,neg_neg,
      add_comm]
  · rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,r,l]
    simp
  · intro K anti both
    have hk : H*K = -(K*H) := by
      have e := comm_two (show K*J = -(J*K) by rw [anti,neg_neg])
        (show K*Y = -(Y*K) by rw [both,neg_neg])
      unfold H
      rw [mul_assoc,anti,mul_neg,← mul_assoc,← e,mul_assoc]
    rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,both,hk]
    simp [add_comm]

end BGT.Gap.Power.Rotations
