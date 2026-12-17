/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JointSample

/-! Two real traces combine into one complex number. The imaginary coordinate vanishes in the real case and on the quaternionic commutant. -/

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

def ctau (J X : E →L[ℝ] E) : ℂ := ⟨tau X,tau (adjoint J*X)⟩

theorem ctau_re (J X : E →L[ℝ] E) : (ctau J X).re = tau X := rfl
theorem ctau_im (J X : E →L[ℝ] E) : (ctau J X).im = tau (adjoint J*X) := rfl

theorem ctau_zero (X : E →L[ℝ] E) : ctau 0 X = (tau X:ℂ) := by
  apply Complex.ext <;> simp [ctau]

theorem ctau_adj (h : adjoint J = -J) (X : E →L[ℝ] E) :
    ctau J (adjoint X) = conj (ctau J X) := by
  apply Complex.ext
  · exact tau_adj _
  simp only [ctau_im,Complex.conj_im]
  rw [← tau_adj (adjoint J*adjoint X),transpose_mul,adjoint_adjoint,adjoint_adjoint,tau_comm,
    h,neg_mul,map_neg,neg_neg]

theorem ctau_cycle (c : J*X = X*J) (h : adjoint J = -J) (Y : E →L[ℝ] E) :
    ctau J (X*Y) = ctau J (Y*X) := by
  apply Complex.ext
  · exact tau_comm _ _
  simp only [ctau_im,h,neg_mul,map_neg]
  rw [← mul_assoc,c,mul_assoc,tau_comm X,← mul_assoc]

theorem ctau_spin (c : J*op U = op U*J) (h : adjoint J = -J) (Z : E →L[ℝ] E) :
    ctau J (spun Z U) = ctau J Z := by
  rw [spun,mul_assoc,ctau_cycle c h,mul_assoc,counit,← map_mul]
  change ctau J (Z*op (U⁻¹*U)) = _
  rw [inv_mul_cancel,map_one,mul_one]

theorem ctau_imaginary (h : Imaginary J) (X : E →L[ℝ] E) :
    ctau J (J*X) = Complex.I * ctau J X := by
  apply Complex.ext
  · rw [ctau_re,Complex.I_mul_re,ctau_im,h.skew,neg_mul,map_neg,neg_neg]
  rw [ctau_im,Complex.I_mul_im,ctau_re,← mul_assoc,h.gram,one_mul]

theorem tau_anticommute (j : Imaginary J) (h : S*J = -(J*S)) : tau S = 0 := by
  have e := tau_comm J (S*J)
  rw [h,mul_neg,← mul_assoc,j.square,neg_mul,one_mul,neg_neg,neg_mul,mul_assoc,
    h,mul_neg,← mul_assoc,j.square,neg_mul,one_mul,neg_neg,map_neg] at e
  linarith

theorem tau_invisible (j : Imaginary J) (h : S*J = -(J*S)) (c : J*M = M*J) :
    tau (S*M) = 0 := by
  apply tau_anticommute j
  rw [mul_assoc,← c,← mul_assoc,h,neg_mul,mul_assoc]

variable [Nontrivial E]

theorem ctau_one (h : adjoint J = -J) : ctau J 1 = 1 := by
  apply Complex.ext <;> simp [ctau,tau_one,tau_skew h]

end Sketch
end BGT.Gap.Power.Rotations
