/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ManyLines
public import PowerGap.EarlyCluster
public import PowerGap.NearScalar

/-! Estimates on a subspace of bounded codimension for rotations and their products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q : ℕ} {ε δ η : ℝ} {P Q : Submodule ℝ E} {u v : ℂ}

def NearOn (V : Rot E) (A : E →L[ℝ] E) (r : ℕ) (ε : ℝ) :=
  ∃ P : Submodule ℝ E, finrank ℝ P ≤ r ∧
    ∀ x ∈ Pᗮ, ‖V x-A x‖ ≤ ε*‖x‖

theorem NearOn.mult (a : NearOn U 1 r ε) (b : NearOn V 1 q δ) :
    NearOn (U*V) 1 (r+q) (ε+δ) := by
  obtain ⟨P,w,p⟩ := a
  obtain ⟨Q,z,f⟩ := b
  refine ⟨P ⊔ Q,(add_rank_bound _ _).trans (Nat.add_le_add w z),?_⟩
  intro x h
  have l := p x (orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) h)
  have g := f x (orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) h)
  change ‖U (V x) - x‖ ≤ _
  rw [add_mul,add_comm (ε*_)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans (add_le_add ?_ l)
  rw [← map_sub,U.norm_map]
  exact g

theorem scalar_norm_on_unit (s : ScalarList J K) (u : ℂ) (n : ‖x‖ = 1) :
    ‖scaleMatrix J u - 1‖ ≤ ‖scaleMatrix J u x - x‖ := by
  have h : scaleMatrix J u - 1 = scaleMatrix J (u-1) := by
    simp [scaleMatrix,sub_smul]
    abel
  change ‖scaleMatrix J u - 1‖ ≤ ‖(scaleMatrix J u - 1) x‖
  rw [h]
  rcases (scalar_cases s).1 with a|a
  · rw [a,scaleMatrix,smul_zero,add_zero,norm_smul,smul_apply,norm_smul,
      one_apply_eq_self,n,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa only [map_one] using norm_op (1 : Rot E))
  refine (scale_bound (Or.inr a) _).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq (x := scaleMatrix J (u-1) x),
    ← adjoint_inner_left,← mul_apply_eq_comp,scale_gram a,smul_apply,
    one_apply_eq_self,real_inner_smul_left,real_inner_self_eq_norm_sq,n,one_pow,mul_one]

theorem NearOn.realign (a : NearOn U 1 q δ) (b : NearOn U (scaleMatrix J u) r η)
    (s : ScalarList J K) (dim : q+r < finrank ℝ E) :
    NearOn U 1 r (δ+2*η) := by
  obtain ⟨Q,w,p⟩ := a
  obtain ⟨P,z,f⟩ := b
  obtain ⟨x,h,n⟩ := perp_unit ((add_rank_bound Q P).trans_lt ((Nat.add_le_add w z).trans_lt dim))
  have k := p x (orthogonal_le (show Q ≤ Q ⊔ P from le_sup_left) h)
  have t := f x (orthogonal_le (show P ≤ Q ⊔ P from le_sup_right) h)
  have u₀ : ‖scaleMatrix J u - 1‖ ≤ η+δ := by
    refine (scalar_norm_on_unit s u n).trans ?_
    rw [n,mul_one] at k t
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans ?_
    rw [norm_sub_rev _ (U x)]
    exact add_le_add t k
  refine ⟨P,z,?_⟩
  intro y hy
  have i := ((scaleMatrix J u-1).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right u₀ (norm_nonneg _))
  rw [sub_apply] at i
  refine (norm_sub_le_norm_sub_add_norm_sub _ (scaleMatrix J u y) _).trans
    ((add_le_add (f y hy) i).trans_eq (by ring))

theorem NearOn.translate (a : NearOn U (scaleMatrix J u) r η)
    (b : NearOn V (scaleMatrix J v) r η) (s : ScalarList J K)
    (close : ‖u-v‖ ≤ η) : NearOn (U⁻¹*V) 1 (r+r) (3*η) := by
  obtain ⟨P,w,p⟩ := a
  obtain ⟨Q,z,f⟩ := b
  refine ⟨P ⊔ Q,(add_rank_bound _ _).trans (Nat.add_le_add w z),?_⟩
  intro x h
  have l := p x (orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) h)
  have g := f x (orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) h)
  have i := ((scaleMatrix J u - scaleMatrix J v).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((scale_difference (scalar_cases s).1 _ _).trans close) (norm_nonneg _))
  rw [sub_apply] at i
  change ‖U.symm (V x) - x‖ ≤ _
  rw [← U.norm_map (_ - _),map_sub,U.apply_symm_apply,norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (scaleMatrix J u x) _).trans ?_
  have e := norm_sub_le_norm_sub_add_norm_sub (scaleMatrix J u x) (scaleMatrix J v x) (V x)
  rw [norm_sub_rev (scaleMatrix J v x) (V x)] at e
  exact (add_le_add l (e.trans (add_le_add i g))).trans_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
