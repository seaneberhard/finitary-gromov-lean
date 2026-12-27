/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMixSlots

/-! The row-operator inequality that controls the two crossed flattenings. -/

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


variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}


omit [FiniteDimensional ℝ E] in
theorem sum_inner_square (v w : A₀ → E) :
    (∑ i, ⟪v i,w i⟫)^2 ≤ (∑ i, ‖v i‖^2)*(∑ i, ‖w i‖^2) := by
  have h := sq_inner_bound (WithLp.toLp 2 v : Rows A₀ E) (WithLp.toLp 2 w)
  simpa only [← real_inner_self_eq_norm_sq,PiLp.inner_apply] using h

theorem operator_sum (M : A₀ → E →L[ℝ] E) (p : 0 ≤ a)
    (h : ∀ u, ∑ i, ‖adjoint (M i) u‖^2 ≤ a*‖u‖^2) (v : A₀ → E) :
    ‖∑ i, M i (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 := by
  let y := ∑ i, M i (v i)
  have e : ∑ i, ⟪v i,adjoint (M i) y⟫ = ‖y‖^2 := by
    simp only [adjoint_inner_right,← sum_inner]
    exact real_inner_self_eq_norm_sq _
  have b := (sum_inner_square v (fun i => adjoint (M i) y)).trans
    (mul_le_mul_of_nonneg_left (h y) (by positivity))
  rw [e,sq (‖y‖^2),← mul_assoc,mul_comm _ a] at b
  change ‖y‖^2 ≤ _
  by_cases f : ‖y‖ = 0
  · rw [f,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg p (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_right b (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm f)) _)

theorem TripleFlat.row (t : TripleFlat z a) (v : A₀ → E) :
    ‖∑ i, mat (z i) (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 :=
  operator_sum (fun i => mat (z i)) t.pos t.left v

theorem TripleFlat.column (t : TripleFlat z a) (v : A₀ → E) :
    ‖∑ i, adjoint (mat (z i)) (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 := by
  apply operator_sum _ t.pos
  simpa only [adjoint_adjoint] using t.right

end Front
end BGT.Gap.Power.Rotations
