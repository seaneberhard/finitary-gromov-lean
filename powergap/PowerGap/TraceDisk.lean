/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ComplexTrace

/-! The two trace coordinates of a contraction lie in the closed unit disk. -/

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

def scaleMatrix (J : E →L[ℝ] E) (z : ℂ) := z.re • (1 : E →L[ℝ] E) + z.im • J

theorem scale_adj (h : adjoint J = -J) (z : ℂ) :
    adjoint (scaleMatrix J z) = scaleMatrix J (conj z) := by
  simp [scaleMatrix,adj_id,h]

theorem scale_gram (h : Imaginary J) (z : ℂ) :
    adjoint (scaleMatrix J z)*scaleMatrix J z = ‖z‖^2 • (1 : E →L[ℝ] E) := by
  rw [scale_adj h.skew,Complex.sq_norm,Complex.normSq_apply]
  simp only [scaleMatrix,Complex.conj_re,Complex.conj_im,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,h.square]
  module

theorem scale_bound (h : J = 0 ∨ Imaginary J) (z : ℂ) :
    ‖scaleMatrix J z‖ ≤ ‖z‖ := by
  have n : ‖(1:E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  rcases h with rfl|h
  · rw [scaleMatrix,smul_zero,add_zero,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) n).trans (Complex.abs_re_le_norm z)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← norm_gram,scale_gram h,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) n

theorem trace_pairing (J M : E →L[ℝ] E) :
    tau (adjoint (scaleMatrix J (ctau J M))*M) = ‖ctau J M‖^2 := by
  rw [scaleMatrix,map_add,map_smulₛₗ,map_smulₛₗ,adj_id,add_mul,smul_mul_assoc,smul_mul_assoc,
    one_mul,map_add,map_smul,map_smul,Complex.sq_norm,Complex.normSq_apply]
  simp [ctau]

theorem ctau_bound (h : J = 0 ∨ Imaginary J) (X : E →L[ℝ] E) : ‖ctau J X‖ ≤ ‖X‖ := by
  by_cases zero : ‖ctau J X‖ = 0
  · rw [zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
  rw [← sq,← trace_pairing]
  refine (le_abs_self _).trans ((tau_bound _).trans ((norm_mul_le _ _).trans ?_))
  rw [adjoint.norm_map]
  exact mul_le_mul_of_nonneg_right (scale_bound h _) (norm_nonneg _)

theorem ctau_small (s : ScalarList J K) (x : ‖X‖ ≤ 1) : ‖ctau J X‖ ≤ 1 :=
  (ctau_bound (scalar_cases s).1 X).trans x

theorem ctau_conj_mul (h : J = 0 ∨ Imaginary J) (X : E →L[ℝ] E) :
    adjoint (scaleMatrix J (ctau J X))*scaleMatrix J (ctau J X) =
      ‖ctau J X‖^2 • (1 : E →L[ℝ] E) := by
  rcases h with rfl|h
  · rw [ctau_zero,scaleMatrix,Complex.ofReal_re,smul_zero,add_zero,map_smulₛₗ,adj_id,
      smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,sq]
    simp
  exact scale_gram h _

end Sketch
end BGT.Gap.Power.Rotations
