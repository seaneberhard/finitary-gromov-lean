/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMixEnergy

/-! Cauchy--Schwarz for the source and coefficient arrays, with the unnormalized energy retained. -/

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


omit [FiniteDimensional ℝ E] in
theorem weight_vector (c : A₀ → ℝ) (x : A₀ → E) :
    ‖∑ i, c i • x i‖^2 ≤ (∑ i, c i^2)*(∑ i, ‖x i‖^2) := by
  have h := norm_sum_le (s:=univ) (fun i => c i • x i)
  have e := (pow_le_pow_left₀ (norm_nonneg _) h 2)
  simp only [norm_smul] at e
  refine e.trans ?_
  simpa only [Real.norm_eq_abs,sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => ‖c i‖) (fun i => ‖x i‖)

omit [FiniteDimensional ℝ E] in
theorem mixture_mono {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (cost : ∑ j, ∑ i, c j i^2 ≤ 1) (mix : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ ∑ i, ‖x i‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine le_trans (b:=(∑ j, ∑ i, c j i^2)*(∑ i, ∑ k, ‖x (i,k)‖^2)) ?_
    (mul_le_of_le_one_left (by positivity) cost)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mix]
  exact weight_vector (c j) (fun i => x (i,k))

omit [FiniteDimensional ℝ E] in
theorem Mixing.linear {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (h : Mixing x c y) (L : E →ₗ[ℝ] F) :
    ∑ j, ‖L (y j)‖^2 ≤ ∑ i, ‖L (x i)‖^2 := by
  exact mixture_mono (x:=L ∘ x) (y:=L ∘ y) h.weights
    (fun j k => by simp only [Function.comp_apply,h.formula,map_sum,map_smul])

end Front
end BGT.Gap.Power.Rotations
