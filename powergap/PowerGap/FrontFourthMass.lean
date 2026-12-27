/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFourthBound

/-! Use a common positive mass ceiling. This also covers an empty spectral sum. -/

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


variable {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)} {x : I → F}

theorem fourth_mass (h : ∀ y ∈ D, ‖y‖ ≤ 1 → ApproxRank (f y) r (9*δ))
    (mem : ∀ i ∈ s, x i ∈ D) (size : ∑ i ∈ s, ‖x i‖^2 ≤ μ)
    (pos : 0 < a) (small : √(r:ℝ) ≤ δ*√a) (mp : 0 < μ)
    (left : a*‖∑ i ∈ s, lg (f (x i))‖ ≤ 3*μ)
    (right : a*‖∑ i ∈ s, rg (f (x i))‖ ≤ 3*μ) :
    ∑ i ∈ s, ‖vec (f (x i))‖^2 ≤ 171*δ^2*μ := by
  have bounds := rank_mass h mem (show 0 < 3*μ/a by positivity)
    ((le_div_iff₀' pos).mpr left) ((le_div_iff₀' pos).mpr right)
  have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) small 2
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt pos.le] at q
  have b : 3*(3*μ/a)*r ≤ 9*δ^2*μ := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_right q mp.le]
  linarith only [bounds,b,mul_le_mul_of_nonneg_left size (sq_nonneg δ)]


end Front
end BGT.Gap.Power.Rotations
