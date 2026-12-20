/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelNear

/-! A scalar approximation on a large subspace survives conjugation. Its phase cancels in a commutator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

theorem NearOn.pull_phase (a : NearOn V (scaleMatrix J u) r η) (U : Rot E)
    (c : J*op U = op U*J) :
    NearOn (U⁻¹*V*U) (scaleMatrix J u) r η := by
  obtain ⟨P,g,p⟩ := a
  refine ⟨P.map (op U⁻¹).toLinearMap,(finrank_map_le _ _).trans g,?_⟩
  intro x hx
  have h : U x ∈ Pᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro y hy
    have w := (mem_orthogonal _ _).mp hx (op U⁻¹ y)
      (show op U⁻¹ y ∈ P.map (op U⁻¹).toLinearMap from ⟨y,hy,rfl⟩)
    rw [← adj_op_inv,adjoint_inner_left] at w
    exact w
  have f := p (U x) h
  rw [U.norm_map] at f
  have s : scaleMatrix J u * op U = op U * scaleMatrix J u := by
    rw [scaleMatrix,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,c,mul_add,
      mul_smul_comm,mul_smul_comm,mul_one]
  have b := DFunLike.congr_fun s x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,op_apply,op_apply] at b
  change ‖U.symm (V (U x)) - scaleMatrix J u x‖ ≤ _
  rwa [← U.norm_map (_ - _),map_sub,U.apply_symm_apply,← b]

theorem NearOn.switch (a : NearOn U (scaleMatrix J u) r η)
    (s : ScalarList J K) (e : 0 ≤ η) (c : J*op V = op V*J) :
    NearOn ((V*U)⁻¹*(U*V)) 1 (r+r) (3*η) := by
  have b := a.translate (a.pull_phase V c) s (by simpa using e)
  rw [mul_inv_rev]
  rwa [mul_assoc,← mul_assoc V⁻¹]

end Sketch
end BGT.Gap.Power.Rotations
