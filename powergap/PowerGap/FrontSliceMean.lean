/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSliceAbsorb

/-! A transfer estimate for operators that almost commute with the averaging support. -/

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


theorem screen_column (x : ‖M*Qᗮ.starProjection‖ ≤ a) (y : commError M X ≤ b) :
    ‖M*tilted Qᗮ X‖ ≤ a+b := by
  have p : ‖Qᗮ.starProjection‖ ≤ 1 := by simpa [tilted] using tilted_bound Qᗮ 1
  have g := (norm_mul_le (M*op X-op X*M) Qᗮ.starProjection).trans
    ((mul_le_of_le_one_right (norm_nonneg _) p).trans y)
  rw [sub_mul,mul_assoc (op X)] at g
  rw [tilted,← mul_assoc,← mul_assoc,op_right]
  refine (norm_le_norm_add_norm_sub (op X*(M*Qᗮ.starProjection))
    (M*op X*Qᗮ.starProjection)).trans ?_
  rw [op_left]
  rw [norm_sub_rev]
  exact add_le_add x g

theorem Screen.transfer (s : Screen Q P μ) (x : ‖M*Qᗮ.starProjection‖ ≤ a)
    (y : ∀ i ∈ μ.atoms, commError M i.2 ≤ b) :
    ‖M*P.starProjection‖ ≤ 2*(a+b) := by
  have e : 1-μ.mean (tilted Q)=μ.mean (tilted Qᗮ) := by
    rw [sub_eq_iff_eq_add',Law.mean,Law.mean,← sum_add_distrib]
    simp only [← smul_add,split_tilt,← sum_smul,μ.total,one_smul]
  refine s.absorb ?_
  rw [e,Law.mean,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ μ.atoms, μ.mass i*(a+b) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (μ.pos i hi)]
      exact mul_le_mul_of_nonneg_left (screen_column x (y i hi)) (μ.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,μ.total,one_mul]

end Front
end BGT.Gap.Power.Rotations
