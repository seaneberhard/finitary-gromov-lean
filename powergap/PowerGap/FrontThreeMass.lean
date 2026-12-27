/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDoubleCuts

/-! The contraction preserves a quantitative amount of mass and has a bounded output covariance. -/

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


theorem ThreeIndex.sum (w : ThreeIndex i₀ j₀ k₀)
    (g : D₀ → D₀ → D₀ → ℝ) :
    (∑ x : Ω → D₀, g (x i₀) (x j₀) (x k₀)) = ∑ i, ∑ j, ∑ k, g i j k := by
  have a := (w.coords D₀).sum_comp (fun y => g y.1 y.2.1 y.2.2)
  simp only [Fintype.sum_prod_type] at a
  exact a

theorem ThreeIndex.energy (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) :
    ∑ x, ‖u x‖^2 = ‖raw z‖^2 := by
  simp only [eq]
  exact (w.sum (fun i j k => ‖doubleRow b₀ z i j k‖^2)).trans (double_mass b₀ z)

theorem TripleFlat.first_bound (t : TripleFlat z a) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) :
    FrameBound u (a^2) := by
  intro y
  simp only [eq]
  exact (w.sum (fun i j k => ⟪doubleRow b₀ z i j k,y⟫^2)).le.trans (t.output b₀ y)

end Front
end BGT.Gap.Power.Rotations
