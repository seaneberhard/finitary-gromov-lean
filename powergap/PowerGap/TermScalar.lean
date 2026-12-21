/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreNear
public import PowerGap.LocalMetric
public import PowerGap.LocalQuadratic

/-! On the large subspace a single column distinguishes close rotations. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

structure TerminalScalar (D : Finset (Rot E)) (J : E →L[ℝ] E)
    (P : Submodule ℝ E) (ε ρ : ℝ) : Prop where
  scalar : ∃ K, ScalarList J K
  base : ∃ v : P, ‖v‖ = 1
  central : ∀ U ∈ D, Commute J (op U)
  phase : ∀ U ∈ D, ud U 1 ≤ ρ → ∃ u, ∀ v : P,
    ‖U (v:E)-scaleMatrix J u (v:E)‖ ≤ ε*‖v‖

theorem slice_on_one (s : ScalarList J K)
    (a : ∀ v : P, ‖U (v:E)-scaleMatrix J u (v:E)‖ ≤ ε*‖v‖)
    {v : P} (n : ‖v‖ = 1) (h : ‖U (v:E)-(v:E)‖ ≤ η) :
    ‖scaleMatrix J u - 1‖ ≤ ε+η := by
  have t := a v
  rw [n,mul_one] at t
  refine (scalar_norm_on_unit s u (show ‖(v:E)‖ = 1 from n)).trans ?_
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U (v:E)) _).trans
    (add_le_add ((norm_sub_rev _ _).le.trans t) h)

theorem TerminalScalar.column (p : TerminalScalar D J P ε ρ)
    (a : U⁻¹*V ∈ D) (small : ud U V ≤ ρ)
    {v : P} (n : ‖v‖ = 1) (h : ‖U (v:E)-V (v:E)‖ ≤ η) (x : P) :
    ‖U (x:E)-V (x:E)‖ ≤ (2*ε+η)*‖x‖ := by
  obtain ⟨u,y⟩ := p.phase _ a ((ud.unit_rel U V).le.trans small)
  have eq (w : P) : ‖(U⁻¹*V) (w:E)-(w:E)‖ = ‖U (w:E)-V (w:E)‖ := by
    change ‖U.symm (V (w:E))-(w:E)‖ = _
    rw [← U.norm_map (_-_),map_sub,U.apply_symm_apply,norm_sub_rev]
  obtain ⟨K,s⟩ := p.scalar
  have t := slice_on_one s y n ((eq v).le.trans h)
  rw [← eq x]
  have i := ((scaleMatrix J u-1).le_opNorm (x:E)).trans
    (mul_le_mul_of_nonneg_right t (norm_nonneg _))
  rw [sub_apply,one_apply_eq_self,Submodule.norm_coe] at i
  exact (norm_sub_le_norm_sub_add_norm_sub _ (scaleMatrix J u (x:E)) _).trans
    ((add_le_add (y x) i).trans_eq (by ring))

end Sketch
end BGT.Gap.Power.Rotations
