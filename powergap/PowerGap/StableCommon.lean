/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Exceptional
public import PowerGap.StableCut

/-! The capturing subspace may be chosen almost invariant at a controlled precision. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S A : E →L[ℝ] E} {P Q : Submodule ℝ E} {x : E} {δ : ℝ}

variable {I : Type} {s : Finset I} {U : I → Rot E} {r m j : ℕ} {τ ε g : ℝ}

theorem Charge.retain (a : Charge s U r j ε g δ S Q) (b : CaptureBudget s U r m τ ε g δ)
    (lt : j < m) (bad : ¬ Captures s U r ε δ Q) :
    ∃ T R, Charge s U r (j+1) ε g δ T R ∧ Fixed s U R.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*((m:ℝ)*ε))) := by
  unfold Captures at bad
  push Not at bad
  obtain ⟨V,rank,comm,x,hx,u,miss⟩ := bad
  have le : (j:ℝ) ≤ m := by exact_mod_cast lt.le
  have sm := a.quad x hx
  rw [u,one_pow,mul_one] at sm
  have small := sm.trans ((mul_le_mul_of_nonneg_right le
    (mul_nonneg (by positivity) b.sep.le)).trans b.small)
  have symm : (S+V.starProjection).toLinearMap.IsSymmetric := a.symm.add V.starProjection_isSymmetric
  have fm : Fixed s U (S+V.starProjection) ((↑(j+1:ℕ):ℝ)*ε) := by
    intro i hi
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact commError_add (a.comm i hi) (comm i hi)
  have q := a.quad.add_proj V
  have size : finrank ℝ (Q ⊔ V : Submodule ℝ E) ≤ 2*r := by
    have := finrank_sup_add_finrank_inf_eq Q V
    have := a.rank
    omega
  have k : (↑(j+1:ℕ):ℝ)*ε ≤ m*ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ m from lt)) b.nonneg
  obtain ⟨R,rk,lim,comm⟩ := q.precise (by have := b.room; omega) b.hard symm
    (fun i hi => (fm i hi).trans k) b.sep b.cost
  refine ⟨S+V.starProjection,R,⟨rk,?_,symm,?_,fm,?_⟩,fun i hi => (comm _).trans ?_⟩
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact lim
  · intro y
    rw [add_apply,inner_add_left,proj_inner]
    exact add_nonneg (a.psd _) (sq_nonneg _)
  · intro A
    obtain ⟨B,e⟩ := energy_gain a.psd u b.positive miss.le small A
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact le_trans (add_le_add le_rfl (a.bound B)) e

  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((fm i hi).trans k)
    (inv_nonneg.mpr b.sep.le)) (by positivity)

theorem CaptureBudget.stable (b : CaptureBudget s U r m τ ε g δ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ Captures s U r ε δ Q ∧
      Fixed s U Q.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*((m:ℝ)*ε))) := by
  by_contra bad
  have build (j : ℕ) (lt : j ≤ m) : ∃ T R, Charge s U r j ε g δ T R ∧
      Fixed s U R.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*((m:ℝ)*ε))) := by
    induction j with
    | zero =>
      refine ⟨_,_,zero_charge,fun i _ => ?_⟩
      have gp := b.sep
      have ep := b.nonneg
      simp only [commError,starProjection_bot,zero_mul,mul_zero,sub_self,norm_zero]
      positivity
    | succ j ih =>
      obtain ⟨T,R,a,c⟩ := ih (by omega)
      exact a.retain b lt (fun h => bad ⟨R,a.rank,h,c⟩)
  obtain ⟨S,_,a,_⟩ := build m le_rfl
  exact b.large.not_ge ((a.bound 0).trans_eq (energy_zero S))

end Sketch
end BGT.Gap.Power.Rotations
