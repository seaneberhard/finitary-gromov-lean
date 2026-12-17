/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PolyTest

/-! The real trace and the normalized real trace on continuous endomorphisms. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dR (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : ℝ := finrank ℝ F

theorem dR_nonneg (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : 0 ≤ dR F :=
  Nat.cast_nonneg _

def realTr : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun X := LinearMap.trace ℝ E X.toLinearMap
  map_add' X Y := by
    rw [← map_add]
    rfl
  map_smul' a X := by
    rw [RingHom.id_apply,← map_smul]
    rfl

def tau : (E →L[ℝ] E) →ₗ[ℝ] ℝ := (dR E)⁻¹ • realTr

theorem tau_eq (X : E →L[ℝ] E) : tau X = (dR E)⁻¹ * realTr X := rfl

theorem realTr_comm (X Y : E →L[ℝ] E) : realTr (X*Y) = realTr (Y*X) :=
  LinearMap.trace_mul_comm ℝ X.toLinearMap Y.toLinearMap

theorem tau_comm (X Y : E →L[ℝ] E) : tau (X*Y) = tau (Y*X) := by
  rw [tau_eq,realTr_comm,tau_eq]

theorem realTr_basis {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E) (X : E →L[ℝ] E) :
    realTr X = ∑ i, ⟪X (b i),b i⟫ := by
  change LinearMap.trace ℝ E X.toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact sum_congr rfl fun i _ => real_inner_comm _ _

variable [FiniteDimensional ℝ E]

theorem dR_one [Nontrivial E] : 1 ≤ dR E := by
  unfold dR
  exact_mod_cast finrank_pos (R := ℝ) (M := E)

theorem dR_pos [Nontrivial E] : 0 < dR E := zero_lt_one.trans_le dR_one

theorem realTr_one : realTr (1 : E →L[ℝ] E) = dR E := LinearMap.trace_one ℝ E

theorem tau_one [Nontrivial E] : tau (1 : E →L[ℝ] E) = 1 := by
  rw [tau_eq,realTr_one,inv_mul_cancel₀ dR_pos.ne']

theorem realTr_bound (X : E →L[ℝ] E) : |realTr X| ≤ dR E * ‖X‖ := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis b]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin (finrank ℝ E)) : |⟪X (b i),b i⟫| ≤ ‖X‖ := by
    refine (inner_estimate _ (b.orthonormal.1 i).le).trans ((X.le_opNorm _).trans ?_)
    rw [b.orthonormal.1,mul_one]
  exact (sum_le_sum fun i _ => h i).trans_eq (by simp [dR])

theorem tau_bound (X : E →L[ℝ] E) : |tau X| ≤ ‖X‖ := by
  by_cases h : dR E = 0
  · simp [tau_eq,h]
  rw [tau_eq,abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E))]
  refine (mul_le_mul_of_nonneg_left (realTr_bound X) (inv_nonneg.mpr (dR_nonneg E))).trans ?_
  rw [← mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem tau_norm (X : E →L[ℝ] E) : ‖tau X‖ ≤ ‖X‖ := by
  rw [Real.norm_eq_abs]
  exact tau_bound _

theorem realTr_adj (X : E →L[ℝ] E) : realTr (adjoint X) = realTr X := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis b,realTr_basis b]
  apply sum_congr rfl
  intro i _
  rw [adjoint_inner_left,real_inner_comm]

theorem tau_adj (X : E →L[ℝ] E) : tau (adjoint X) = tau X := by
  rw [tau_eq,realTr_adj,tau_eq]

theorem realTr_rank (x y : E) : realTr (rankOne ℝ x y) = ⟪y,x⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [realTr_basis b,← b.sum_inner_mul_inner y x]
  apply sum_congr rfl
  intro i _
  rw [rankOne_apply,real_inner_smul_left,real_inner_comm x]

end Sketch
end BGT.Gap.Power.Rotations
