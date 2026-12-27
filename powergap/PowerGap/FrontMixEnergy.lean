/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPartialEnergy

/-! The lower bound for the twice-contracted tensor uses only two energy estimates. -/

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


structure Mixing (x : A₀ × C₀ → E) (c : B₀ → A₀ → ℝ) (y : B₀ × C₀ → E) : Prop where
  source : ∑ i, ‖x i‖^2 ≤ 1
  weights : ∑ j, ∑ i, c j i ^ 2 ≤ 1
  formula : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)

theorem Mixing.lower {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (h : Mixing x c y) :
    (∑ p, ‖y p‖^2)^4 ≤ (Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  let v (i : A₀) : Rows C₀ E := WithLp.toLp 2 fun k => x (i,k)
  let w (j : B₀) : Rows C₀ E := WithLp.toLp 2 fun k => y (j,k)
  have ex : ∑ i, ‖v i‖^2 ≤ 1 := (tuple_energy x).le.trans h.source
  have e : ∀ j, w j = ∑ i, c j i • v i := by
    intro j
    ext k
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    exact h.formula j k
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,← tuple_energy y]
  exact (pow_le_pow_left₀ (sq_nonneg _) (weighted_energy ex h.weights e) 2).trans (trace_loss y)

end Front
end BGT.Gap.Power.Rotations
