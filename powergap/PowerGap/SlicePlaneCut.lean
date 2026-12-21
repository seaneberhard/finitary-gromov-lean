/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneCommon

/-! Cutting the averaged operator gives a common plane of small codimension. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}
variable [DecidableEq (Rot E)] {S D : Finset (Rot E)} {m : ℕ}

structure ScalarPlane (D S : Finset (Rot E)) (J : E →L[ℝ] E)
    (P : Submodule ℝ E) (s : ℕ) (ε : ℝ) : Prop where
  codim : finrank ℝ Pᗮ ≤ 160*s
  active : ∀ V ∈ S, ∃ u, ‖(op V-scaleMatrix J u)*P.starProjection‖ ≤ ε
  invariant : ∀ U ∈ D, commError P.starProjection U ≤ ε

omit [Nontrivial E] [DecidableEq (Rot E)] in
theorem cut_joint (b : ‖A‖ ≤ 1) (f : ‖vec (A-1)‖^2 ≤ 10*s)
    (w : ∀ V ∈ S, ∃ u, ‖(op V-scaleMatrix J u)*A‖ ≤ δ)
    (t : ∀ U ∈ D, commError A U ≤ δ)
    (pos : 0 < g) (small : g ≤ 1) (low : (finrank ℝ E:ℝ)*g ≤ 1/4)
    (cut : cutError (finrank ℝ E) g δ ≤ ε) (scale : δ*g⁻¹*g⁻¹ ≤ ε) :
    ∃ P : Submodule ℝ E, ScalarPlane D S J P s ε := by
  obtain ⟨P,B,h⟩ := gram_cut (adjoint A) pos small
  have v : ‖adjoint A‖ ≤ 1 := (adjoint.norm_map A).le.trans b
  have z := h.tiny.trans (Real.sqrt_le_iff.mpr
    ⟨by norm_num,low.trans_eq (by norm_num : (1:ℝ)/4 = (1/2)^2)⟩)
  refine ⟨P,co_plane f z,?_,?_⟩
  · intro W u
    obtain ⟨y,e⟩ := w W u
    refine ⟨y,?_⟩
    have bnd : ‖(op W-scaleMatrix J y) * adjoint (adjoint A)‖ ≤ δ := by
      rwa [adjoint_adjoint]
    exact (active_projection h v bnd).trans scale
  intro U u
  have p := commError_gram v ((commError_adjoint A U).le.trans (t U u))
  exact (h.proj (op U)).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ g⁻¹))
    (sq_nonneg _)).trans cut)

end Sketch
end BGT.Gap.Power.Rotations
