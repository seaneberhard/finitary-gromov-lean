/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTailAbsorb

/-! One left shift makes the weighted spectral majorant small over a pair of independent draws. -/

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


theorem draw_shift (path : ProjectionPath D Q n P₀)
    (sc : ScalarList J K) (f : forbidden J K Q = Q) (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (half : dR E ≤ 2*dR Qᗮ)
    (p : ‖M‖ ≤ 1) (h : ‖vec M‖^2 ≤ dR E/10^20) (c : ‖P₀*adjoint M‖ ≤ 1/100000)
    (μ : Law E) (w : ∀ R S, 0 ≤ W R S) (b : ∀ R S, W R S ≤ 4) (d : 4*dR E ≤ 100^k) :
    ∃ X, RotationPath D Q J K n X ∧
      twoDraw μ (fun R S => charged W M k (X*R) S) ≤
        twoDraw μ (fun R S => W (X*R) S)/4+exp (-(dR E/10^8))*weightBound (dR E) k := by
  let B (i : Mark E × Mark E) := i.1.2*i.2.2⁻¹
  let ht (i : Mark E × Mark E) := μ.mass i.1 * μ.mass i.2
  have pos (i) (u : i ∈ μ.atoms ×ˢ μ.atoms) : 0 ≤ ht i :=
    mul_nonneg (μ.pos _ (mem_product.mp u).1) (μ.pos _ (mem_product.mp u).2)
  obtain ⟨X,r,g⟩ := path.tail sc f dim half p h c B pos (weights_total μ)
  refine ⟨X,r,?_⟩
  rw [draw_weights,draw_weights]
  have u : 0 ≤ weightBound (dR E) k := by unfold weightBound dR;positivity
  refine (rare_bound (fun i : Mark E × Mark E => 1/1000 < ‖M*op (X*B i)*M‖) (fun i => charged W M k (X*i.1.2) i.2.2)
    (fun i => W (X*i.1.2) i.2.2) pos (fun _ _ => w _ _) ?_
    (fun _ _ => charged_bound p (b _ _) k)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right g u))
  intro i _ l
  apply charged_low (w _ _) k _ d
  rw [cross,mul_assoc X]
  exact le_of_not_gt l

end Front
end BGT.Gap.Power.Rotations
