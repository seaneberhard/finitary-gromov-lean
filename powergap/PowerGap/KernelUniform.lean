/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelControl
public import PowerGap.KernelAction

/-! A uniform restriction estimate after any permitted right translate. -/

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

omit [FiniteDimensional ℝ E] in
theorem kernel_twist (U V X W : Rot E) (A : E →L[ℝ] E) :
    (op V-op U)*op X*op W*A =
      op (U*(X*W)) * ((op ((X*W)⁻¹*(U⁻¹*V)*(X*W))-1)*A) := by
  have e : U*(X*W)*((X*W)⁻¹*(U⁻¹*V)*(X*W)) = V*(X*W) := by group
  rw [← mul_assoc (op (U*(X*W))),mul_sub,mul_one,← map_mul op,e]
  rw [sub_mul,sub_mul,← map_mul op,← map_mul op,← map_mul op,← map_mul op]
  simp only [mul_assoc]

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}

theorem ArcControl.uniform (g : ArcControl E C J K r η δ ρ)
    (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (p : P = forbidden J K Q) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (fee : dR E*(tower t 1164810)⁻¹ ≤ 1/32)
    (near : NearOn (U⁻¹*V) 1 (r+r) (3*η))
    (inside : ∀ i ∈ law.atoms, (X*i.2)⁻¹*(U⁻¹*V)*(X*i.2) ∈ C)
    (c : 0 ≤ ε) (a : 16*(δ^2 + dR E*(tower t 1164810)⁻¹) ≤ ε^2) :
    ‖(op V-op U)*op X*Pᗮ.starProjection‖ ≤ ε := by
  obtain ⟨A,f,cost,small⟩ := g.stable
  refine kernel_restrict big h g.scalar p dim f cost fee ?_ ?_ c a
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_op _)).trans ?_)
    exact (norm_sub_le _ _).trans ((add_le_add (norm_op V) (norm_op U)).trans_eq (by norm_num))
  intro i hi
  rw [kernel_twist]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans
    (small _ (inside i hi) (near.pull _)))

end Sketch
end BGT.Gap.Power.Rotations
