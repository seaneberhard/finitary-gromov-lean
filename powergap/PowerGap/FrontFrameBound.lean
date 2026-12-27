/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMixtureBound

/-! Equivalent forms of a covariance norm bound, used for flattening a tensor. -/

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


def FrameBound (x : A₀ → E) (a : ℝ) : Prop :=
  ∀ u, ∑ i, ⟪x i,u⟫^2 ≤ a*‖u‖^2

omit [FiniteDimensional ℝ E] in
theorem sq_inner_bound (u v : E) :
    ⟪u,v⟫^2 ≤ ‖u‖^2 * ‖v‖^2 := by
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) u v) 2

omit [FiniteDimensional ℝ E] in
theorem FrameBound.of_sum {x : A₀ → E} (p : 0 ≤ a)
    (op : ∀ f : A₀ → ℝ, ‖∑ i, f i • x i‖^2 ≤ a * ∑ i, f i^2) : FrameBound x a := by
  intro u
  let f := fun i => ⟪x i,u⟫
  change (∑ i, f i ^ 2) ≤ a*‖u‖^2
  have e : ⟪∑ i, f i • x i,u⟫ = ∑ i, f i^2 := by
    simp only [f,sum_inner,real_inner_smul_left,sq]
  have h := (sq_inner_bound _ u).trans (mul_le_mul_of_nonneg_right (op f) (sq_nonneg _))
  rw [e,sq (∑ i, f i^2),mul_right_comm a] at h
  by_cases q : ∑ i, f i^2 = 0
  · rw [q];positivity
  exact le_of_mul_le_mul_right h
    (lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm q))

theorem FrameBound.op {x : A₀ → E} (h : FrameBound x a) (p : 0 ≤ a) :
    ‖mat (raw x)‖ ≤ a := by
  apply bilinear_cap _ p
  intro f g
  rw [raw_at,sum_inner,mul_sum,mul_add]
  refine (sum_le_sum (g:=fun i => ⟪x i,f⟫^2 + ⟪x i,g⟫^2) fun i _ => ?_).trans ?_
  · rw [real_inner_smul_left]
    linarith only [sq_nonneg (⟪x i,f⟫-⟪x i,g⟫)]
  rw [sum_add_distrib]
  exact add_le_add (h f) (h g)

end Front
end BGT.Gap.Power.Rotations
