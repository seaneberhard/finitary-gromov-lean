/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SmallProjection

/-! Averaging conjugations by the scalar list. Missing units in the real or complex case are represented by zero. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

def units4 (J K : E →L[ℝ] E) : Fin 4 → E →L[ℝ] E := ![1,J,K,J*K]

def plusConj (J D : E →L[ℝ] E) := D + adjoint J * D * J

def fourConj (R : Fin 4 → E →L[ℝ] E) (D : E →L[ℝ] E) :=
  ∑ i, adjoint (R i) * D * R i

theorem double_conj (J K D : E →L[ℝ] E) :
    fourConj (units4 J K) D = plusConj K (plusConj J D) := by
  simp [fourConj,units4,Fin.sum_univ_succ,plusConj,adj_id,transpose_mul,mul_add,add_mul,
    mul_assoc,add_assoc]

theorem scalar_cases (h : ScalarList J K) : (J = 0 ∨ Imaginary J) ∧
    (K = 0 ∨ Imaginary K) ∧ K*J = -(J*K) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨j,rfl⟩ | ⟨j,k,a⟩
  · simp
  · simp [j]
  exact ⟨.inr j,.inr k,a⟩

theorem scalar_norm (h : J = 0 ∨ Imaginary J) : ‖J‖ ≤ 1 := by
  rcases h with rfl|h
  · simp
  exact h.norm

theorem units4_bound (h : ScalarList J K) (i : Fin 4) : ‖units4 J K i‖ ≤ 1 := by
  obtain ⟨j,k,_⟩ := scalar_cases h
  fin_cases i
  · change ‖(1:E →L[ℝ] E)‖ ≤ 1
    simpa only [map_one] using norm_op (1 : Rot E)
  · exact scalar_norm j
  · exact scalar_norm k
  · exact mul_small (scalar_norm j) (scalar_norm k)

theorem plusConj_comm (h : J = 0 ∨ Imaginary J) (D : E →L[ℝ] E) :
    J * plusConj J D = plusConj J D * J := by
  rcases h with rfl|h
  · simp
  rw [plusConj,h.skew,mul_add,add_mul,neg_mul,neg_mul,mul_neg,neg_mul,
    ← mul_assoc,← mul_assoc,h.square,mul_assoc _ J J,h.square]
  simp [add_comm]

theorem plusConj_keeps (h : K = 0 ∨ Imaginary K) (anti : K*J = -(J*K)) (c : J*D = D*J) :
    J * plusConj K D = plusConj K D * J := by
  rcases h with rfl|h
  · simpa [plusConj] using c
  have a : J*K = -(K*J) := by rw [anti,neg_neg]
  rw [plusConj,h.skew,mul_add,add_mul,c,neg_mul,neg_mul,mul_neg,neg_mul,← mul_assoc,
    ← mul_assoc,a,neg_mul,neg_mul,neg_neg]
  rw [mul_assoc K J D,c]
  simp only [mul_assoc,anti,mul_neg,neg_neg]

theorem units4_comm (h : ScalarList J K) (D : E →L[ℝ] E) :
    J * fourConj (units4 J K) D = fourConj (units4 J K) D * J ∧
    K * fourConj (units4 J K) D = fourConj (units4 J K) D * K := by
  rw [double_conj]
  obtain ⟨j,k,a⟩ := scalar_cases h
  exact ⟨plusConj_keeps k a (plusConj_comm j D),plusConj_comm k _⟩

end Sketch
end BGT.Gap.Power.Rotations
