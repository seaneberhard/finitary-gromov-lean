/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairProjection

/-! The normalized mean of the conjugates of a low-rank projection is a covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}


def normalizedTilt (law : Law E) (P : Submodule ℝ E) (μ : ℝ) :=
  μ⁻¹ • law.mean (tilted P)

theorem trace_tilt (P : Submodule ℝ E) (U : Rot E) :
    realTr (tilted P U) ≤ (finrank ℝ P:ℝ) := by
  have h := tilted_test P U 1
  rw [mul_one,vec_trace,adjoint_one,one_mul] at h
  exact h.le.trans (tilted_rank P U)

theorem trace_tilt_mean (P : Submodule ℝ E) (law : Law E) :
    realTr (law.mean (tilted P)) ≤ (finrank ℝ P:ℝ) := by
  rw [Law.mean,map_sum]
  calc
    _ ≤ ∑ i ∈ law.atoms, law.mass i*(finrank ℝ P:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (trace_tilt _ _) (law.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,law.total,one_mul]

theorem tilt_cov (law : Law E) (mp : 0 < μ) (rk : (finrank ℝ P:ℝ) ≤ μ) :
    Covariance (normalizedTilt law P μ) := by
  constructor
  · intro x y
    have e : ⟪law.mean (tilted P) x,y⟫ = ⟪x,law.mean (tilted P) y⟫ :=
      tilted_symmetric law P x y
    change ⟪normalizedTilt law P μ x,y⟫ = ⟪x,normalizedTilt law P μ y⟫
    rw [normalizedTilt,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,e]
  · intro x
    rw [real_inner_comm,normalizedTilt,smul_apply,real_inner_smul_right]
    apply mul_nonneg (by positivity)
    simp only [Law.mean,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right,
      tilted_inner]
    exact sum_nonneg fun i hi => mul_nonneg (law.pos i hi) (sq_nonneg _)
  intro b
  rw [← realTr_basis b,normalizedTilt,map_smul,smul_eq_mul,inv_mul_le_iff₀ mp,mul_one]
  exact (trace_tilt_mean P law).trans rk


end Front
end BGT.Gap.Power.Rotations
