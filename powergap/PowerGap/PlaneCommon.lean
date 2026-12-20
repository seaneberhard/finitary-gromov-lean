/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneCut
public import PowerGap.PlaneConjugates

/-! A single large plane is nearly invariant and controls all the near identities. -/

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

variable [Nontrivial E] [DecidableEq (Rot E)]

structure CommonPlane (D S : Finset (Rot E)) (P : Submodule ℝ E) (r : ℕ) (η ε : ℝ) : Prop where
  codim : finrank ℝ Pᗮ ≤ 160*r
  active : ∀ W ∈ S, NearOn W 1 (r+r) (3*η) → ‖(op W-1)*P.starProjection‖ ≤ ε
  invariant : ∀ U ∈ D, commError P.starProjection U ≤ ε

theorem ArcControl.plane (arc : ArcControl E C J K r η δ ρ)
    (conjugates : ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ S, U⁻¹*W*U ∈ C)
    (many : 4*(finrank ℝ E:ℝ) < m*δ^2)
    (pos : 0 < g) (small : g ≤ 1) (low : (finrank ℝ E:ℝ)*g ≤ 1/4)
    (cut : cutError (finrank ℝ E) g δ ≤ ε) (scale : δ*g⁻¹*g⁻¹ ≤ ε) :
    ∃ P : Submodule ℝ E, CommonPlane D S P r η ε := by
  obtain ⟨A,b,f,w,t⟩ := arc.active conjugates many
  obtain ⟨P,B,h⟩ := gram_cut (adjoint A) pos small
  have v : ‖adjoint A‖ ≤ 1 := (adjoint.norm_map A).le.trans b
  have z := h.tiny.trans (Real.sqrt_le_iff.mpr
    ⟨by norm_num,low.trans_eq (by norm_num : (1:ℝ)/4 = (1/2)^2)⟩)
  refine ⟨P,co_plane f z,?_,?_⟩
  · intro W u y
    apply le_trans _ scale
    apply active_projection h v
    rw [adjoint_adjoint]
    exact w W u y
  intro U u
  have p := commError_gram v ((commError_adjoint A U).le.trans (t U u))
  exact (h.proj (op U)).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ g⁻¹))
    (sq_nonneg _)).trans cut)

end Sketch
end BGT.Gap.Power.Rotations
