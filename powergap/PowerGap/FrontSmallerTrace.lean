/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontAlignTwo

/-! The trace of a supported tensor sees only the newly added directions. -/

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


omit [Fintype Ω] in
theorem smaller_trace (s : ScalarList J K) (g : Aligned b₀ z₁ (forbidden J K P))
    (support : ∀ j, x j ∈ (forbidden J K P)ᗮ) (z₀ : Finset D₀)
    (v : UnitIndex J K) {j : Option Ω} (hj : j ≠ none) :
    CutGram.compress (clipped z₀ᶜ (colours b₀ J K v)) none j (scalars b₀ x) =
      CutGram.compress (clipped (z₀ᶜ ∩ z₁) (colours b₀ J K v)) none j (scalars b₀ x) := by
  funext y
  simp only [CutGram.compress,LinearMap.coe_mk,AddHom.coe_mk,traceAt]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  by_cases m : a ∈ z₁
  · by_cases n : c ∈ z₁
    · simp [clipped,gate,m,n]
    simp [clipped,block_entry s g v m n]
  have e : scalars b₀ x (Function.update (Function.update y none a) j c) = 0 := by
    rw [scalars,Function.update_of_ne (Ne.symm hj),Function.update_self]
    exact (mem_orthogonal' _ _).mp (support _) _ (g.right _ m)
  rw [e,mul_zero,mul_zero]

end Front
end BGT.Gap.Power.Rotations
