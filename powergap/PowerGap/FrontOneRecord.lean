/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontHarmonic

/-! A single projected column can be fixed to high precision by a small restriction of the labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open ContinuousLinearMap TensorProduct InnerProductSpace
variable [Finite I] [FiniteDimensional ℝ F] [DecidableEq (Rot E)]
  {b : ℕ} {V₀ : Submodule ℝ F} {ε : ℝ}

theorem shrink_record (R : Rot E → Rot F)
    (near : Fixed (relatives s B) R V₀.starProjection δ)
    (d : 0 ≤ δ) (ne : s.Nonempty) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ V₀ ≤ b) {y : F} (hy : y ∈ V₀) (norm : ‖y‖ ≤ 1) :
    ∃ z ∈ s, ∃ v, Shrink s v (2^b) ∧ ∀ i ∈ v, ∀ j ∈ v,
      ‖R ((B z)⁻¹*B i) y-R ((B z)⁻¹*B j) y‖ ≤ ε := by
  obtain ⟨z,hz⟩ := ne
  have f : Fixed s (fun i => R ((B z)⁻¹*B i)) V₀.starProjection δ :=
    fun _ h => near _ (rel_pair hz h)
  obtain ⟨g,c,h⟩ := record_one f d fit room ⟨y,hy⟩ norm
  obtain ⟨v,sub,_,p,same⟩ := select_color g s (fun i => op (B i)) (-1) ⟨z,hz⟩
  refine ⟨z,hz,v,labels_keep ⟨z,hz⟩ sub (B:=B) (p.trans (Nat.mul_le_mul_right _ c)),?_⟩
  exact fun i hi j hj => h i (sub hi) j (sub hj) (same _ hi _ hj)

variable [FiniteDimensional ℝ E] {H : Submodule ℝ (E ⊗[ℝ] E)}

omit [FiniteDimensional ℝ F] in
theorem fix_matrix (near : Fixed (relatives s B) (fun U => congrIsometry U U) H.starProjection δ)
    (d : 0 ≤ δ) (ne : s.Nonempty) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*finrank ℝ H ≤ b) {Y : E ⊗[ℝ] E} (hy : Y ∈ H) (norm : ‖Y‖ ≤ 1) :
    ∃ v, Shrink s v (2^b) ∧ Fixed (relatives v B) id (mat Y) ε := by
  obtain ⟨z,_,v,c,h⟩ := shrink_record _ near d ne fit room hy norm
  refine ⟨v,c,?_⟩
  intro X hx
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack hx
  rw [id_eq,← act_rebase (B z),← mat_act,← mat_act,← map_sub]
  exact (mat_op _).trans (h i hi j hj)


end Front
end BGT.Gap.Power.Rotations
