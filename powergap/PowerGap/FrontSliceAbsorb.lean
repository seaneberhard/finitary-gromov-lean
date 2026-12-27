/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSliceProject

/-! An estimate on the good columns of every conjugate transfers to the selected projection. -/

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

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}


theorem Screen.absorb (s : Screen Q P μ) (h : ‖M*(1-μ.mean (tilted Q))‖ ≤ ε) :
    ‖M*P.starProjection‖ ≤ 2*ε := by
  let Z := μ.mean (tilted Q)
  let R := P.starProjection
  have c : R*Z = Z*R := s.reduce _ rfl
  have p : R*R=R := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)
  have r : ‖R‖ ≤ 1 := by simpa [R,tilted] using tilted_bound P 1
  have b := (norm_mul_le (M*R) (Z*R)).trans
    (mul_le_mul_of_nonneg_left s.small (norm_nonneg _))
  rw [← mul_assoc, mul_assoc M R, c, mul_assoc M, mul_assoc Z,p] at b
  have a : ‖M*(1-Z)*R‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) r).trans h)
  have e : M*R=M*(1-Z)*R+M*(Z*R) := by
    rw [mul_sub,mul_one,sub_mul,mul_assoc M Z,sub_add_cancel]
  have n : ‖M*R‖ ≤ ‖M*(1-Z)*R‖+‖M*(Z*R)‖ := (congrArg norm e).le.trans (norm_add_le _ _)
  change ‖M*R‖ ≤ 2*ε
  linarith only [a,b,n]

end Front
end BGT.Gap.Power.Rotations
