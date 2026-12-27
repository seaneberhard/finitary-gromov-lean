/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontMiddleChoice

/-! The projected score on a rounded fibre. -/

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



variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}



open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}


omit [DecidableEq (Rot E)] in
theorem prediction_flat (A₁ : Finset (Rot E)) (U Z : Rot E) (h : A₂.Nonempty) :
    (𝔼 X ∈ A₂, prediction P A₁ U Z X) ≤ (1+level P A₁)^2*level P A₂ := by
  simp only [prediction,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,dot_mean]
  exact test_complete _ _ _ _ (shifted_norm (lead P A₁) U Z).symm

omit [DecidableEq (Rot E)] in
theorem predict_round (h : A₁.Nonempty) (p : 0 ≤ ε)
    (cl : ‖op (X*R₀*Y⁻¹)-op Z‖ ≤ ε) :
    forecast P A₁ R₀ (X,Y) ≤ prediction P A₁ R₀ Z X + 6*ε := by
  have u : ‖op X*P.starProjection‖ ≤ 1 := by rw [op_left];exact P.starProjection_norm_le
  have w := shifted_error (lead_small P h) R₀ cl u
  have v := shifted_error (lead_small P h) R₀ cl (lead_small P h)
  simp only [forecast,prediction]
  linarith only [(abs_le.mp v).1,mul_le_mul_of_nonneg_left (abs_le.mp w).2
    (show 0 ≤ 2*(1+level P A₁) by linarith only [level_nn P A₁]),
    mul_le_mul_of_nonneg_right (level_le P h) p]

theorem predict_fibre {F : Finset (Rot E × Rot E)}
    (h : A₁.Nonempty) (p : 0 ≤ ε)
    (ne : F.Nonempty) (inj : Set.InjOn Prod.fst (↑F : Set (Rot E × Rot E)))
    (close : ∀ x ∈ F, ‖op (x.1*R₀*x.2⁻¹)-op Z‖ ≤ ε) :
    (𝔼 x ∈ F, forecast P A₁ R₀ x) ≤ (1+level P A₁)^2*level P (F.image Prod.fst)+6*ε := by
  have q := prediction_flat (P:=P) A₁ R₀ Z (ne.image Prod.fst)
  rw [expect_image inj] at q
  refine (expect_le_expect (s := F) (g := fun x => prediction P A₁ R₀ Z x.1+6*ε)
    (fun x e => predict_round h p (close x e))).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add q le_rfl

end Front
end BGT.Gap.Power.Rotations
