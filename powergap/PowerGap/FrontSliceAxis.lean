/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSliceGap

/-! Exact commutation and spectral control on the complement of the selected upper space. -/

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


theorem axis_orthogonal_op (P : Submodule ℝ E) :
    Pᗮ.starProjection = 1-P.starProjection := by
  ext x
  exact starProjection_orthogonal_val x

theorem upper_comm (h : Diagonal e₀ M val₀) (sep : Separated s₀ val₀ δ)
    (p : 0 < δ) (c : M*N=N*M) :
    (axis e₀ s₀)ᗮ.starProjection * N = N * (axis e₀ s₀)ᗮ.starProjection := by
  have v := h.cut (X:=N) (e:=0) sep p (by rw [c,sub_self,norm_zero])
  have g : (axis e₀ s₀).starProjection*N=N*(axis e₀ s₀).starProjection := by
    rw [mul_zero,mul_zero] at v
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm v (norm_nonneg _)))
  rw [axis_orthogonal_op,sub_mul,mul_sub,one_mul,mul_one,g]

theorem lower_cut (h : Diagonal e₀ M val₀) (sep : Separated s₀ val₀ δ)
    (p : 0 < δ) (l : ∀ i ∉ s₀, |val₀ i| ≤ 1/2) :
    ‖M*(axis e₀ s₀)ᗮ.starProjection‖ ≤ 1/2 := by
  have a := h.residual s₀ 0 (by norm_num : (0:ℝ) ≤ 1/2) (by simpa using l)
  rw [zero_smul,sub_zero,upper_comm h sep p rfl] at a
  exact a

theorem fixed_orthogonal (h : Fixed D id P.starProjection ε) :
    Fixed D id Pᗮ.starProjection ε := by
  intro U u
  rw [commError,axis_orthogonal_op,sub_mul,mul_sub,mul_one,one_mul,sub_sub_sub_cancel_left,
    norm_sub_rev]
  exact h _ u

end Front
end BGT.Gap.Power.Rotations
