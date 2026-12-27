/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFourthCompress

/-! A fourth-moment bound for the total energy of any family in a subspace of approximately small rank. -/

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


theorem rank_line (h : ApproxRank W r (δ*b)) (ap : 0 ≤ α) :
    6*α*‖vec W‖^2 ≤ 6*α*δ^2*b^2 + 9*α^2*r + ‖vec (lg W)‖^2 := by
  have u := mul_le_mul_of_nonneg_left h.quadratic ap
  have v := sq_nonneg (3*α*√(r:ℝ)-‖vec (lg W)‖)
  have d := congrArg ((α^2)*·) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) r))
  linarith only [u,v,d]

variable {D : Submodule ℝ F} {f : F →ₗ[ℝ] (E →L[ℝ] E)} {x : I → F}

theorem rank_mass (h : ∀ y ∈ D, ‖y‖ ≤ 1 → ApproxRank (f y) r δ)
    (mem : ∀ i ∈ s, x i ∈ D) (ap : 0 < α)
    (left : ‖∑ i ∈ s, lg (f (x i))‖ ≤ α) (right : ‖∑ i ∈ s, rg (f (x i))‖ ≤ α) :
    ∑ i ∈ s, ‖vec (f (x i))‖^2 ≤ 2*δ^2*(∑ i ∈ s, ‖x i‖^2)+3*α*r := by
  have t := fourth_sum (f:=f) (fun y hy => rank_line (rank_all h y hy) ap.le) mem
  have l := gram_sum (fun i => f (x i)) lg lg_bound left
  have q := gram_sum (fun i => f (x i)) rg rg_bound right
  apply le_of_mul_le_mul_left _ ap
  linarith only [t,l,q]


end Front
end BGT.Gap.Power.Rotations
