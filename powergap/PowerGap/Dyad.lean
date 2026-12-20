/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LogPotential

/-! First and second moments use the same finite weights. A dyad is the Hilbert tensor corresponding to the unnormalized rank-one covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

def dyad (x : F) := x ⊗ₜ[ℝ] x

theorem dyad_inner (x y : F) : ⟪dyad x,dyad y⟫ = ⟪x,y⟫^2 := by
  rw [dyad,dyad,inner_tmul,sq]

theorem dyad_norm (x : F) : ‖dyad x‖ = ‖x‖^2 := by rw [dyad,norm_tmul,sq]

theorem dyad_le (p : ‖x‖ ≤ 1) : ‖dyad x‖ ≤ 1 := by
  rw [dyad_norm]
  exact pow_le_one₀ (norm_nonneg _) p

theorem dyad_sub (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) : ‖dyad x-dyad y‖ ≤ 2*‖x-y‖ := by
  have h : dyad x-dyad y = (x-y) ⊗ₜ[ℝ] x+y ⊗ₜ[ℝ] (x-y) := by
    rw [dyad,dyad,sub_tmul,tmul_sub]
    abel
  rw [h,two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_tmul,norm_tmul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) p)
    (mul_le_of_le_one_left (norm_nonneg _) q)

variable [FiniteDimensional ℝ F]

theorem dyad_rot (V : Rot F) (x : F) : dyad (V x) = adRot V (dyad x) := by
  change _ = congrIsometry V V (x ⊗ₜ[ℝ] x)
  rw [congrIsometry_apply,congr_tmul]
  rfl

def second (ν : Law F) (x : F) := ν.mean (fun V => dyad (V x))

omit [FiniteDimensional ℝ F] in
theorem second_le (ν : Law F) (p : ‖x‖ ≤ 1) : ‖second ν x‖ ≤ 1 :=
  mean_norm _ fun V => dyad_le ((V.norm_map _).le.trans p)

theorem dyad_id (x : F) : ⟪dyad x,vec (1 : F →L[ℝ] F)⟫ = ‖x‖^2 := by
  refine (real_inner_comm (vec (1 : F →L[ℝ] F)) (dyad x)).trans ?_
  rw [dyad,← mat_inner,mat_vec]
  exact real_inner_self_eq_norm_sq _

theorem second_id (ν : Law F) (x : F) : ⟪second ν x,vec (1 : F →L[ℝ] F)⟫ = ‖x‖^2 := by
  rw [second,ν.mean_inner]
  simp only [dyad_id,LinearIsometryEquiv.norm_map,Law.mean_const]

omit [FiniteDimensional ℝ F] in
theorem second_test (ν : Law F) (x z : F) :
    ⟪second ν x,dyad z⟫ = ν.mean (fun V => ⟪V x,z⟫^2) := by
  rw [second,ν.mean_inner]
  simp only [dyad_inner]

end Sketch
end BGT.Gap.Power.Rotations
