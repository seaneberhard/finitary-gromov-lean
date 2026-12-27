/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFrameBound

/-! A bound on a single source slot controls the joint covariance of the mixed rows. -/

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


def Across (x : A₀ × C₀ → E) (a : ℝ) := ∀ f : C₀ → ℝ,
  ∑ i, ‖∑ k, f k • x (i,k)‖^2 ≤ a * ∑ k, f k^2

variable {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}

omit [FiniteDimensional ℝ E] in
theorem Mixing.slices (h : Mixing x c y) (p : 0 ≤ a) (g : Across x a) (j : B₀) :
    FrameBound (fun k => y (j,k)) ((∑ i, c j i ^2)*a) := by
  refine FrameBound.of_sum (by positivity) fun f => ?_
  have u : ∑ k, f k • y (j,k) = ∑ i, c j i • ∑ k, f k • x (i,k) := by
    simp only [h.formula,smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => smul_comm _ _ _
  rw [u,mul_assoc]
  exact (weight_vector (c j) (fun i => ∑ k, f k • x (i,k))).trans
    (mul_le_mul_of_nonneg_left (g f) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem Mixing.frame (h : Mixing x c y) (p : 0 ≤ a) (g : Across x a) :
    FrameBound y a := by
  intro z
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun j _ => h.slices p g j z).trans ?_
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left p h.weights) (sq_nonneg _)

end Front
end BGT.Gap.Power.Rotations
