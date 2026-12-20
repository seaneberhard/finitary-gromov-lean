/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelNear
public import PowerGap.KernelBase

/-! Combine the phase selection, coarse separation and simultaneous contraction bounds. -/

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

variable [Nontrivial E] [DecidableEq (Rot E)] {ρ : ℝ}

structure ArcControl (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (Rot E)] (C : Finset (Rot E))
    (J K : E →L[ℝ] E) (r : ℕ) (η δ ρ : ℝ) : Prop where
  scalar : ScalarList J K
  access : ∃ (D : Finset (Rot E)) (H m : ℕ) (ε θ : ℝ), CoreAccess D J H m C ∧
    Early D J ε θ ∧ CoreBudget E ε η δ H m r
  scale : 0 ≤ ρ
  small : ρ ≤ 1
  fit : 8*((r+r:ℕ):ℝ) + 2*dR E*(3*η)^2 ≤ dR E*ρ^2
  fraction : 320*(r:ℝ) ≤ dR E

theorem ArcControl.phase (g : ArcControl E C J K r η δ ρ) (c : V ∈ C)
    (high : 1/100 < bias J V) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ NearOn V (scaleMatrix J u) r η := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  exact NearOn.arc g.scalar (p.one z.steps c) b z.powers z.nn z.tiny z.few z.scale z.room high

omit [Nontrivial E] in
theorem ArcControl.nonneg (g : ArcControl E C J K r η δ ρ) : 0 ≤ η := by
  obtain ⟨_,_,_,_,_,_,_,z⟩ := g.access
  exact z.scale

theorem ArcControl.near (g : ArcControl E C J K r η δ ρ)
    (a : NearOn (U⁻¹*V) 1 (r+r) (3*η)) : separation U V ≤ ρ :=
  a.frame_close (mul_nonneg (by norm_num) g.nonneg) g.scale g.fit

theorem ArcControl.stable (g : ArcControl E C J K r η δ ρ) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖frame (A-1)‖^2 ≤ 1/32 ∧
      ∀ V ∈ C, NearOn V 1 (r+r) (3*η) → ‖(op V-1)*A‖ ≤ δ := by
  obtain ⟨D,H,m,ε,θ,p,b,z⟩ := g.access
  let B := C.filter (fun V => NearOn V 1 (r+r) (3*η))
  have w (V) (v : V ∈ B) : 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η) := by
    have a := (mem_filter.mp v).2
    have d : NearOn (1⁻¹*V) 1 (r+r) (3*η) := by simpa using a
    exact ⟨by simpa using close_high J ((g.near d).trans g.small),a⟩
  obtain ⟨A,f,a,h⟩ := (p.subset (show B ⊆ C from filter_subset _ _)).stable g.scalar b z w
  refine ⟨A,f,?_,fun V v a => h V (mem_filter.mpr ⟨v,a⟩)⟩
  rw [vec_scale] at a
  apply le_of_mul_le_mul_left _ (dR_pos (E := E))
  linarith only [a,g.fraction]

end Sketch
end BGT.Gap.Power.Rotations
