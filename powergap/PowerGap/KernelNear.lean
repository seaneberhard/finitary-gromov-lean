/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreEstimate
public import PowerGap.RotationDistance
public import PowerGap.CommutatorStep

/-! Once phases agree, nearness to the identity survives conjugation and implies small normalized distance. -/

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
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

theorem NearOn.pull (a : NearOn V 1 r η) (U : Rot E) :
    NearOn (U⁻¹*V*U) 1 r η := by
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
  change ‖U.symm (V (U x)) - x‖ ≤ _
  rwa [← U.norm_map (_ - _),map_sub,U.apply_symm_apply]

variable [Nontrivial E]

theorem close_high (J : E →L[ℝ] E) (p : separation U V ≤ 1) :
    1/100 < bias J (U⁻¹*V) := by
  have a := pow_le_pow_left₀ (norm_nonneg _) p 2
  rw [norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at a
  exact lt_of_lt_of_le (by linarith only [a]) (real_le_bias J _)

theorem NearOn.frame_close (a : NearOn (U⁻¹*V) 1 r η) (nn : 0 ≤ η)
    (ep : 0 ≤ ε) (small : 8*r + 2*dR E*η^2 ≤ dR E*ε^2) :
    separation U V ≤ ε := by
  have f := a.energy nn
  rw [vec_scale] at f
  apply le_of_sq_le_sq _ ep
  rw [← separation_left U⁻¹,inv_mul_cancel,separation_symm,separation_eq,map_one]
  exact le_of_mul_le_mul_left (f.trans small) dR_pos

end Sketch
end BGT.Gap.Power.Rotations
