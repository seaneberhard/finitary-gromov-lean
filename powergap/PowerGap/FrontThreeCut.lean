/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThreeIndex

/-! A vector and scalar estimate for each slot suffice for every proper cut. -/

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


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}


variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}


def BothCuts (u : (Ω → D₀) → E) (i : Ω) (a : ℝ) :=
  ∀ o : Finset Ω, o = {i} ∨ o = ({i} : Finset Ω)ᶜ →
    purity (splitSet o D₀) u ≤ a*∑ x, ‖u x‖^2

theorem ThreeIndex.bounds (w : ThreeIndex i₀ j₀ k₀) (p : 0 ≤ a)
    (h : D₀ → D₀ → D₀ → E)
    (eq : ∀ x, u x = h (x i₀) (x j₀) (x k₀))
    (test : ∀ v : D₀ → E, ∑ j, ∑ k, (∑ i, ⟪h i j k,v i⟫)^2 ≤ a*∑ i, ‖v i‖^2)
    (dual : ∀ g : D₀ → ℝ, ∑ j, ∑ k, ‖∑ i, g i • h i j k‖^2 ≤ a*∑ i, g i^2) :
    BothCuts u i₀ a := by
  let f := fun i (v : D₀×D₀) => h i v.1 v.2
  rintro o (rfl|rfl)
  · apply vector_cut (g:=f) (w.coop D₀) p eq
    intro v
    rw [Fintype.sum_prod_type]
    exact test v
  apply scalar_cut (g:=f) (w.coop D₀) p eq
  intro g
  rw [Fintype.sum_prod_type]
  exact dual g

end Front
end BGT.Gap.Power.Rotations
