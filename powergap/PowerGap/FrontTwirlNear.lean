/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwirlTest

/-! Removing the auxiliary mean for an already almost invariant operator. -/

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




omit [FiniteDimensional ℝ E] in
theorem mean_carry_close (w : LawWords law D n) (u : Fixed (D^n) id M ε) :
    ‖M-law.mean (carryOp M)‖ ≤ ε := by
  have e : M = ∑ i ∈ law.atoms, law.mass i • M := by
    rw [← sum_smul,law.total,one_smul]
  unfold Law.mean
  conv_lhs => arg 1;lhs;rw [e]
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ law.atoms, law.mass i*ε := by
      refine sum_le_sum fun i hi => ?_
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (law.pos i hi)]
      have b : commError M i.2 ≤ ε := u _ (w i hi)
      rw [commError_as_conjugate] at b
      exact mul_le_mul_of_nonneg_left b (law.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,law.total,one_mul]

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem carry_perturb (v : commError N X ≤ a) (w : ‖M-N‖ ≤ b) :
    commError M X ≤ a+2*b := by
  have p : ‖(M-N)*op X-op X*(M-N)‖ ≤ 2*b := by
    refine (norm_sub_le _ _).trans ?_
    rw [op_right,op_left,two_mul]
    exact add_le_add w w
  unfold commError at *
  refine (norm_le_norm_add_norm_sub (N*op X-op X*N) (M*op X-op X*M)).trans (add_le_add v ?_)
  rw [norm_sub_rev]
  rw [sub_mul,mul_sub] at p
  convert p using 2
  abel

end Front
end BGT.Gap.Power.Rotations
