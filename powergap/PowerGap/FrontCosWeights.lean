/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCosLower

/-! Spectral weights of a projection in a real orthonormal basis. -/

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

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}


def cosWeight (e : OrthonormalBasis ι ℝ E) (P : Submodule ℝ E) (i : ι) :=
  ⟪P.starProjection (e i),e i⟫

theorem cos_weight_unit (e : OrthonormalBasis ι ℝ E) (P : Submodule ℝ E) (i : ι) :
    0 ≤ cosWeight e P i ∧ cosWeight e P i ≤ 1 := by
  have p : cosWeight e P i = ‖P.starProjection (e i)‖^2 := by
    rw [cosWeight,← real_inner_self_eq_norm_sq,
      inner_starProjection_left_eq_right P (e i) (P.starProjection (e i)),
      starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),real_inner_comm]
  rw [p]
  exact ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) ((P.norm_starProjection_apply_le _).trans_eq
    (e.orthonormal.norm_eq_one _))⟩

theorem cos_weight_sum (e : OrthonormalBasis ι ℝ E) (P : Submodule ℝ E) :
    ∑ i, cosWeight e P i = realTr P.starProjection := (realTr_basis e _).symm

theorem cos_projected (P : Submodule ℝ E) (X : Rot E) :
    realTr (P.starProjection * op X) = realTr (P.starProjection * cosOp X) := by
  have a := realTr_adj (P.starProjection*op X)
  rw [transpose_mul,proj_adj,reverse_adj,realTr_comm] at a
  rw [cosOp,mul_smul_comm,mul_add,map_smul,map_add,a,smul_eq_mul]
  ring

theorem cos_weight_power (h : Diagonal e (cosOp X) c₁) (P : Submodule ℝ E) (n : ℕ) :
    realTr (P.starProjection*op (X^n)) = ∑ i, cosWeight e P i * turnCos n (c₁ i) := by
  rw [cos_projected,realTr_basis e]
  apply sum_congr rfl
  intro i _
  change ⟪P.starProjection (cosOp (X^n) (e i)),e i⟫ = _
  rw [cosOp_eval h,map_smul,real_inner_smul_left,mul_comm,cosWeight]

end Front
end BGT.Gap.Power.Rotations
