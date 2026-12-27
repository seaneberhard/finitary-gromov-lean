/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPaySmall

/-! Compare a fourth degree test with its weighted spectral majorant before a shift. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

variable {W H₀ : Rot E → Rot E → ℝ} {R₀ S₀ : Rot E} {Ω₀ : Type}


omit [FiniteDimensional ℝ E] in
theorem rare_bound (bad : I → Prop) [DecidablePred bad] (F G : I → ℝ)
    (w : ∀ i ∈ s, 0 ≤ w₀ i) (p : ∀ i ∈ s, 0 ≤ G i)
    (h : ∀ i ∈ s, ¬bad i → F i ≤ G i/4) (u : ∀ i ∈ s, F i ≤ a) :
    (∑ i ∈ s, w₀ i * F i) ≤ (∑ i ∈ s, w₀ i * G i)/4+(∑ i ∈ s with bad i, w₀ i)*a := by
  rw [Finset.sum_div,sum_filter,Finset.sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  split
  · exact (mul_le_mul_of_nonneg_left (u i hi) (w i hi)).trans
      (le_add_of_nonneg_left (div_nonneg (mul_nonneg (w i hi) (p i hi)) (by norm_num)))
  next m =>
    rw [zero_mul,add_zero,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h i hi m) (w i hi)

theorem draw_pay (μ : Law E) (M : E →L[ℝ] E) (k : ℕ) (p : ∀ R S, 0 ≤ W R S)
    (c : 0 ≤ a) (h : ∀ r ∈ μ.atoms, ∀ s ∈ μ.atoms,
      ‖cross M r.2 s.2‖ ≤ 1/100 → W r.2 s.2 ≤ a) :
    twoDraw μ W ≤ a+twoDraw μ (charged W M k) := by
  rw [draw_weights,draw_weights]
  conv => rhs; lhs; rw [← one_mul a,← weights_total μ,Finset.sum_mul]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨u,v⟩ := mem_product.mp hi
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (μ.pos _ u) (μ.pos _ v))
  rcases le_or_gt ‖cross M i.1.2 i.2.2‖ (1/100) with l | l
  · exact (h _ u _ v l).trans (le_add_of_nonneg_right (charged_pos (p _ _) _ _))
  exact (charged_pay (p _ _) k l).trans (le_add_of_nonneg_left c)

end Front
end BGT.Gap.Power.Rotations
