/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationVariance

/-! A skew increment is quadratically close to an exact rotation, by the finite-dimensional polar lemma. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {D X : F →L[ℝ] F} {w r ε : ℝ} {g : F}

theorem skew_inner_zero (sk : adjoint X = -X) (g : F) : ⟪g,X g⟫ = 0 := by
  have h := X.adjoint_inner_left g g
  rw [sk,neg_apply,inner_neg_left,real_inner_comm g] at h
  linarith only [h]

theorem skew_shift (sk : adjoint X = -X) (b : ‖X‖^2 ≤ ε) (g : F) :
    ‖g‖ ≤ ‖(1+X) g‖ ∧ ‖(1+X) g‖ ≤ (1+ε)*‖g‖ := by
  have p := (sq_nonneg _).trans b
  have y : ‖(1+X) g‖^2 = ‖g‖^2+‖X g‖^2 := by
    change ‖g+X g‖^2 = _
    rw [norm_add_sq_real,skew_inner_zero sk]
    ring
  constructor
  · exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans y.ge) (norm_nonneg _)
  · have l := pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm g) 2
    rw [mul_pow] at l
    apply le_of_sq_le_sq _ (by positivity)
    rw [y,mul_pow]
    have e : 1+‖X‖^2 ≤ (1+ε)^2 := by linarith only [p,b,sq_nonneg ε]
    linarith only [l,mul_le_mul_of_nonneg_right e (sq_nonneg ‖g‖)]

theorem skew_motion (sk : adjoint X = -X) (b : ‖X‖^2 ≤ ε) (q : ε < 1) :
    ∃ U : Rot F, ∀ g, ‖U g-(g+X g)‖ ≤ 3*ε*‖g‖ := by
  let T := (1-ε) • (1+X)
  have e : 0 ≤ ε := (sq_nonneg _).trans b
  have p := sub_pos.mpr q
  have ha (g : F) : ‖T g‖ = (1-ε)*‖(1+X) g‖ := by
    unfold T
    rw [smul_apply,norm_smul,Real.norm_of_nonneg p.le]
  have r : ‖T‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro g
    rw [ha]
    refine (mul_le_mul_of_nonneg_left (skew_shift sk b g).2 p.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg ε]) (norm_nonneg _)
  obtain ⟨U,h⟩ := polar T e q r fun g => (mul_le_mul_of_nonneg_left
    (skew_shift sk b g).1 p.le).trans_eq (ha g).symm
  refine ⟨U,fun g => ?_⟩
  have a : ‖U g-T g‖ ≤ ε*‖g‖ :=
    ((op U-T).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have c : ‖T g-(g+X g)‖ ≤ 2*ε*‖g‖ := by
    change ‖(1-ε) • ((1+X) g)-(1+X) g‖ ≤ _
    rw [sub_smul,one_smul,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg e]
    refine (mul_le_mul_of_nonneg_left (skew_shift sk b g).2 e).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [q,e]) (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T g) _).trans (by linarith only [a,c])

end Sketch
end BGT.Gap.Power.Rotations
