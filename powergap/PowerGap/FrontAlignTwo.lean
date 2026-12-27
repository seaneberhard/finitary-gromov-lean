/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEigenNest

/-! Choosing a common orthonormal basis on the old and the enlarged exceptional spaces. -/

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


open Submodule InnerProductSpace ContinuousLinearMap CutGram
variable [FiniteDimensional ℝ E] {P C : Submodule ℝ E}
  {J K : E →L[ℝ] E} {Ω D₀ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype D₀] [DecidableEq D₀]
  {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ z₁ : Finset D₀} {x : (Ω → D₀) → E}


theorem aligned_index (b : OrthonormalBasis D₀ ℝ E)
    (h : ∀ j, Pᗮ.starProjection (b j) = 0 ∨ b j ∈ Pᗮ) :
    ∃ q, Aligned b q P := by
  classical
  refine ⟨univ.filter (fun j => b j ∈ Pᗮ),fun j => ?_⟩
  simp only [gate,mem_filter,mem_univ,true_and]
  split
  next g => rw [one_smul,starProjection_eq_self_iff.mpr g]
  next g => rw [zero_smul,(h j).resolve_right g]

theorem align_two (h : P ≤ C) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (q w : Finset (Fin (finrank ℝ E))),
      Aligned b q C ∧ Aligned b w P := by
  let A := Cᗮ.starProjection + Pᗮ.starProjection
  have g : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪Cᗮ.starProjection x + Pᗮ.starProjection x,y⟫ =
      ⟪x,Cᗮ.starProjection y + Pᗮ.starProjection y⟫
    rw [inner_add_left,inner_add_right]
    exact congrArg₂ (·+·) (Cᗮ.starProjection_isSymmetric x y) (Pᗮ.starProjection_isSymmetric x y)
  obtain ⟨b,a,e⟩ := exists_diagonal g
  have f (j) := eigen_nest (orthogonal_le h) (y := b j) (η := a j) (e.eval j)
  obtain ⟨q,hq⟩ := aligned_index b (fun j => (f j).1)
  obtain ⟨w,hw⟩ := aligned_index b (fun j => (f j).2)
  exact ⟨b,q,w,hq,hw⟩

theorem aligned_extra_count (a : Aligned b₀ z₀ C) (b : Aligned b₀ z₁ P) :
    (z₀ᶜ ∩ z₁).card ≤ finrank ℝ (extra P C) := by
  rw [← axis_rank b₀]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,h⟩ := mem_inter.mp x.prop
  exact ⟨b.left _ h,a.right _ (mem_compl.mp g)⟩

end Front
end BGT.Gap.Power.Rotations
