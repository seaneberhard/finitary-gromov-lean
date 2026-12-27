/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTailWeight

/-! The spectral majorant absorbs a fixed fraction on the favorable event. -/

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


theorem charged_low (p : 0 ≤ W R₀ S₀) (k : ℕ) (v : ‖cross M R₀ S₀‖ ≤ 1/1000)
    (d : 4*dR E ≤ 100^k) : charged W M k R₀ S₀ ≤ W R₀ S₀/4 := by
  have g := (tail_trace_bounds (cross M R₀ S₀) k).2
  have e : 0 ≤ dR E := by unfold dR; positivity
  have q : gauge M k R₀ S₀ ≤ dR E*((1/1000)^2)^k :=
    g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) v 2) k) e)
  unfold charged
  rw [mul_left_comm,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ p
  refine (mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 10000^k)).trans ?_
  rw [mul_left_comm,← mul_pow,show (10000:ℝ)*((1/1000)^2) = 100⁻¹ by norm_num,
    inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [d]

omit [FiniteDimensional ℝ E] in
theorem draw_weights (μ : Law E) (W : Rot E → Rot E → ℝ) :
    twoDraw μ W =
      ∑ i ∈ μ.atoms ×ˢ μ.atoms, μ.mass i.1*μ.mass i.2*W i.1.2 i.2.2 := by
  simp only [twoDraw,Law.mean,smul_eq_mul,Finset.sum_product,mul_assoc,Finset.mul_sum]

omit [FiniteDimensional ℝ E] in
theorem weights_total (μ : Law E) :
    ∑ i ∈ μ.atoms ×ˢ μ.atoms, μ.mass i.1*μ.mass i.2 = 1 := by
  simp only [Finset.sum_product,← Finset.mul_sum,μ.total,mul_one]

omit [FiniteDimensional ℝ E] in
theorem shift_first (u : StableTest μ X k δ) (p : 0 ≤ δ) (m : n ≤ k)
    (W : Rot E → Rot E → ℝ) (w : ∀ S, PolyTest n a (fun R => W R S)) :
    |twoDraw μ W - twoDraw μ (fun R S => W (X*R) S)| ≤ a*δ := by
  rw [draws_comm,draws_comm μ (fun R S => W (X*R) S)]
  exact mean_atoms μ _ _ fun i _ => u.poly p m (w i.2)

end Front
end BGT.Gap.Power.Rotations
