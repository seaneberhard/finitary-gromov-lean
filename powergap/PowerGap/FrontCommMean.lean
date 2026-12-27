/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCommFrame

/-! Taking expectations keeps the square of the projected trace. -/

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


open scoped commutatorElement

variable [Nontrivial E]

omit [DecidableEq (Rot E)] in
theorem comm_center (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ a) (X : Rot E) :
    |tau (P.starProjection*op X)| ≤ ‖μ.mean (commFrame P X)‖+a := by
  have d := mean_atoms μ (fun _ => tau (P.starProjection*op X))
    (fun U => ⟪commFrame P X U,frame (op (1 : Rot E))⟫) (δ := a) (by
      intro i hi
      rw [comm_one]
      have v := projected_turn (h i hi) (i.2⁻¹*X*i.2)
      rwa [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_assoc,
        mul_inv_cancel,mul_one] at v)
  erw [μ.mean_const,← μ.mean_inner (commFrame P X) (frame (op (1 : Rot E)))] at d
  have s := inner_estimate (μ.mean (commFrame P X)) (frame_unit (1 : Rot E)).le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp d).1,(abs_le.mp s).1],
    by linarith only [(abs_le.mp d).2,(abs_le.mp s).2]⟩



theorem comm_square (h : ∀ i ∈ μ.atoms, commError P.starProjection i.2 ≤ a) (X : Rot E) :
    ‖μ.mean (commFrame P X)‖^2 ≤
      (symLaw μ).mean (fun U => tau (P.starProjection*op ⁅X,U⁆))+a := by
  rw [sym_eval,← real_inner_self_eq_norm_sq]
  have d := mean_atoms μ (fun V => μ.mean (fun U => tau (P.starProjection*op ⁅X,U*V⁻¹⁆)))
    (fun V => ⟪commFrame P X V,μ.mean (commFrame P X)⟫) (δ := a) (by
      intro j _
      erw [real_inner_comm (μ.mean (commFrame P X)) (commFrame P X j.2),
        μ.mean_inner (commFrame P X) (commFrame P X j.2)]
      exact mean_atoms _ _ _ (fun i hi => comm_close (h i hi) X _))
  erw [← μ.mean_inner (commFrame P X) (μ.mean (commFrame P X))] at d
  linarith only [(abs_le.mp d).1]

end Front
end BGT.Gap.Power.Rotations
