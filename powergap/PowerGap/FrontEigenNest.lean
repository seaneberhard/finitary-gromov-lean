/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontManyTests

/-! Two nested orthogonal projections have a common eigenbasis. -/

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


theorem eigen_nest (h : P ≤ C) {y : E}
    (e : P.starProjection y + C.starProjection y = η • y) :
    (P.starProjection y = 0 ∨ y ∈ P) ∧ (C.starProjection y = 0 ∨ y ∈ C) := by
  have a := congrArg P.starProjection e
  rw [map_add,proj_nested h,proj_nested le_rfl,map_smul,← two_smul ℝ] at a
  have g : η = 2 ∨ P.starProjection y = 0 := by
    have m : (η-2) • P.starProjection y = 0 := by rw [sub_smul,a,sub_self]
    exact (smul_eq_zero.mp m).imp sub_eq_zero.mp id
  have b (k : η ≠ 0) : y ∈ C := by
    have v : η • y ∈ C := e ▸ C.add_mem (h (proj_mem P y)) (proj_mem C y)
    simpa only [inv_smul_smul₀ k] using C.smul_mem η⁻¹ v
  rcases g with g|g
  · subst η
    have l := b (by norm_num)
    rw [starProjection_eq_self_iff.mpr l,two_smul] at e
    exact ⟨.inr (starProjection_eq_self_iff.mp (add_right_cancel e)),.inr l⟩
  refine ⟨.inl g,?_⟩
  by_cases m : η = 0
  · rw [m,zero_smul,g,zero_add] at e
    exact .inl e
  exact .inr (b m)

end Front
end BGT.Gap.Power.Rotations
