/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSeedScreen

/-! The two-sided conjugation operator for arbitrary contractions. -/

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


def carryOp (M : E →L[ℝ] E) (U : Rot E) : E →L[ℝ] E :=
  op U*M*op U⁻¹

omit [FiniteDimensional ℝ E] in
theorem carryOp_bound (a : ‖M‖ ≤ 1) (U : Rot E) : ‖carryOp M U‖ ≤ 1 := by
  rw [carryOp,op_right,op_left];exact a

theorem carryOp_change (a : ‖M‖ ≤ 1) (U V : Rot E)
    (h : ‖op U-op V‖ ≤ ρ) : ‖carryOp M U - carryOp M V‖ ≤ 2*ρ := by
  have g : ‖op U⁻¹ - op V⁻¹‖ ≤ ρ := by
    change ‖op U.symm-op V.symm‖ ≤ ρ
    rw [← counit,← counit,← map_sub,adjoint.norm_map]
    exact h
  have e : carryOp M U-carryOp M V = (op U-op V)*M*op U⁻¹ +
      op V*(M*(op U⁻¹-op V⁻¹)) := by
    rw [carryOp,carryOp,sub_mul,sub_mul,← mul_assoc,mul_sub]
    abel
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [op_right]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) a).trans h)
  rw [op_left]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans g)

omit [FiniteDimensional ℝ E] in
theorem carryOp_shift (M : E →L[ℝ] E) (V U : Rot E) :
    carryOp M (V*U) = op V * carryOp M U * op V⁻¹ := by
  simp only [carryOp,mul_inv_rev,map_mul,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem carryOp_mean (law : Law E) (M : E →L[ℝ] E) (V : Rot E) :
    law.mean (fun U => carryOp M (V*U)) =
      op V * law.mean (carryOp M) * op V⁻¹ := by
  simp only [Law.mean,carryOp_shift,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem carryOp_fix (a : ‖M‖ ≤ 1)
    (h : law.Compares A₁ ρ ε ε) (p : 0 ≤ ρ) (q : 0 ≤ ε) :
    Fixed A₁ id (law.mean (carryOp M)) (2*ε+(1+ε)*(2*ρ)+2*ε) := by
  intro V hv
  have b :
      ‖law.mean (fun U => carryOp M (V*U))-law.mean (carryOp M)‖ ≤
        2*ε+(1+ε)*(2*ρ)+2*ε := by
    refine opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
    have u (U) : ‖carryOp M U z‖ ≤ 1 := (le_opNorm _ _).trans
      ((mul_le_of_le_one_right (by positivity) hz.le).trans (carryOp_bound a U))
    have g (U W : Rot E) (d : ‖op U - op W‖ ≤ ρ) :
        ‖carryOp M U z-carryOp M W z‖ ≤ 2*ρ := by
      rw [← sub_apply]
      exact (le_opNorm _ _).trans
        ((mul_le_of_le_one_right (by positivity) hz.le).trans (carryOp_change a U W d))
    simpa only [Law.mean,_root_.sum_apply,smul_apply,sub_apply] using
      h.vector q hv (f := fun U => carryOp M U z) u g (by positivity)
  rw [carryOp_mean,← op_right V,sub_mul,mul_assoc _ (op V⁻¹),← map_mul,inv_mul_cancel,
    map_one,mul_one,norm_sub_rev] at b
  exact b


end Front
end BGT.Gap.Power.Rotations
