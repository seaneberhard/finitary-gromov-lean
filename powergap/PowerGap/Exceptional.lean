/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Rayleigh

/-! One small exceptional space simultaneously controls every sufficiently invariant small projection. -/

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

def Captures (s : Finset I) (U : I → Rot E) (r : ℕ) (ε δ : ℝ) (Q : Submodule ℝ E) :=
  ∀ P : Submodule ℝ E, finrank ℝ P ≤ r → Fixed s U P.starProjection ε →
    ∀ x ∈ Qᗮ, ‖x‖ = 1 → ‖P.starProjection x‖ ≤ δ

structure CaptureBudget (s : Finset I) (U : I → Rot E) (r m : ℕ) (τ ε g δ : ℝ) :
    Prop where
  hard : Rigid s (fun i => op (U i)) r τ
  room : 3*r ≤ finrank ℝ E
  nonneg : 0 ≤ ε
  sep : 0 < g
  cost : (finrank ℝ E : ℝ)^2 * (g⁻¹*((m:ℝ)*ε)) ≤ τ
  positive : 0 ≤ δ
  small : (m:ℝ)*((finrank ℝ E:ℝ)*g) ≤ δ^2/4
  large : (finrank ℝ E:ℝ) < (m:ℝ)*(δ^2/4)

structure Charge (s : Finset I) (U : I → Rot E) (r j : ℕ) (ε g δ : ℝ)
    (S : E →L[ℝ] E) (Q : Submodule ℝ E) : Prop where
  rank : finrank ℝ Q ≤ r
  quad : Below S Q ((j:ℝ)*((finrank ℝ E:ℝ)*g))
  symm : S.toLinearMap.IsSymmetric
  psd : ∀ x, 0 ≤ ⟪S x,x⟫
  comm : Fixed s U S (j*ε)
  bound : ∀ A, j*(δ^2/4) ≤ energy S A

theorem zero_charge : Charge s U r 0 ε g δ 0 ⊥ where
  rank := by simp
  quad := fun _ _ => by simp
  symm := by intro x y; simp
  psd := by simp
  comm := fun _ _ => by simp [commError]
  bound := fun A => by
    have z : vec (0 : E →L[ℝ] E) = 0 := mat_injective (by rw [mat_vec,map_zero])
    simp [energy,z]

theorem Charge.increase (a : Charge s U r j ε g δ S Q) (b : CaptureBudget s U r m τ ε g δ)
    (lt : j < m) (bad : ¬ Captures s U r ε δ Q) :
    ∃ T R, Charge s U r (j+1) ε g δ T R := by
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
  obtain ⟨R,rk,lim⟩ := q.compress size b.hard b.room symm
    (fun i hi => (fm i hi).trans k) b.sep b.cost
  refine ⟨S+V.starProjection,R,rk,?_,symm,?_,fm,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact lim
  · intro y
    rw [add_apply,inner_add_left,proj_inner]
    exact add_nonneg (a.psd _) (sq_nonneg _)
  · intro A
    obtain ⟨B,e⟩ := energy_gain a.psd u b.positive miss.le small A
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact le_trans (add_le_add le_rfl (a.bound B)) e

theorem CaptureBudget.common (b : CaptureBudget s U r m τ ε g δ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ Captures s U r ε δ Q := by
  by_contra! bad
  have build (j : ℕ) (lt : j ≤ m) : ∃ T R, Charge s U r j ε g δ T R := by
    induction j with
    | zero => exact ⟨_,_,zero_charge⟩
    | succ j ih =>
      obtain ⟨T,R,a⟩ := ih (by omega)
      exact a.increase b lt (bad R a.rank)
  obtain ⟨S,_,a⟩ := build m le_rfl
  exact b.large.not_ge ((a.bound 0).trans_eq (energy_zero S))

end Sketch
end BGT.Gap.Power.Rotations
