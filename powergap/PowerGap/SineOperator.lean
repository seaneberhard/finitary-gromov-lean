/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JointAxes
public import PowerGap.OpeningWord

/-! For a commuting complex structure the sine and cosine operators are commuting real symmetric maps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {X Y J K : E →L[ℝ] E} {x : E} {z : ℂ}

def sine (J : E →L[ℝ] E) (V : Rot E) := J * (cosOp V - op V)

omit [FiniteDimensional ℝ E] in
theorem comm_inv (a : Commute J (op V)) : Commute J (op V⁻¹) := by
  have w : op V * op V⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have y : op V⁻¹ * op V = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  change J*op V⁻¹ = op V⁻¹*J
  calc
    _ = op V⁻¹*(op V*J)*op V⁻¹ := by rw [← mul_assoc,y,one_mul]
    _ = _ := by rw [← a.eq,mul_assoc,mul_assoc,w,mul_one]

omit [FiniteDimensional ℝ E] in
theorem comm_cos (a : Commute J (op V)) : Commute J (cosOp V) :=
  (a.add_right (comm_inv a)).smul_right _

omit [FiniteDimensional ℝ E] in
theorem comm_sine (a : Commute J (op V)) : Commute (cosOp V) (sine J V) :=
  (comm_cos a).symm.mul_right ((Commute.refl _).sub_right (comm_cos (Commute.refl _)).symm)

theorem sine_symm (j : Imaginary J) (a : Commute J (op V)) :
    (sine J V).toLinearMap.IsSymmetric := by
  have c : adjoint (cosOp V) = cosOp V := by
    rw [cosOp,map_smulₛₗ,map_add,counit,counit,starRingEnd_apply,star_trivial]
    change (2:ℝ)⁻¹ • (op V⁻¹+op V⁻¹⁻¹) = _
    rw [inv_inv,add_comm]
  have e : adjoint (sine J V) = sine J V := by
    have b : cosOp V - op V⁻¹ = -(cosOp V-op V) := by
      unfold cosOp
      module
    rw [sine,transpose_mul,map_sub,c,show adjoint (op V) = op V⁻¹ from counit V,j.skew,b,neg_mul_neg]
    exact ((comm_cos a).sub_right a).symm.eq
  intro x y
  change ⟪sine J V x,y⟫ = ⟪x,sine J V y⟫
  rw [← adjoint_inner_left,e]

theorem restore (j : Imaginary J) (V : Rot E) : cosOp V + J*sine J V = op V := by
  rw [sine,← mul_assoc,j.square,neg_one_mul]
  abel

theorem phase_axes (j : Imaginary J) (a : Commute J (op V)) :
    ∃ (d : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (w : Fin (finrank ℝ E) → ℂ),
      ∀ i, op V (d i) = scaleMatrix J (w i) (d i) := by
  obtain ⟨d,r,s,e,f⟩ := common_axes (cosOp_symm V) (sine_symm j a) (comm_sine a)
  refine ⟨d,fun i => ⟨r i,s i⟩,?_⟩
  intro i
  rw [← restore j V,add_apply,mul_apply_eq_comp,e.eval,f.eval,map_smul,scaleMatrix,add_apply,
    smul_apply,smul_apply,one_apply_eq_self]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
