/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EmpiricalField

/-! A small Hilbert–Schmidt error gives uniform lower bounds outside a small exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace TensorProduct Submodule ContinuousLinearMap
set_option exponentiation.threshold 3600000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {t k : ℕ} {big : 600001 ≤ t} {T Q W : Submodule ℝ F} {N M : F ⊗[ℝ] F}
  {ε : ℝ} {f : F → F} {V U : Rot F} {x y z g : F}

theorem sample_rank_budget (big : 600001 ≤ t) :
    invPower t 300755 ≤ power t 299864*(invPower t 300308)^2 := by
  rw [invPower_pow,invPower,invPower,← one_div,← div_eq_mul_inv,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul,power_mul]
  exact power_mono big (by decide)

theorem small_perturbation (b : ‖mat (N-M)*Qᗮ.starProjection‖ ≤ ε) (v : z ∈ Qᗮ) :
    ⟪M,dyad z⟫ ≤ ⟪N,dyad z⟫+ε*‖z‖^2 := by
  have p := (le_opNorm (mat (N-M)*Qᗮ.starProjection) z).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  change ‖mat (N-M) (Qᗮ.starProjection z)‖ ≤ _ at p
  rw [starProjection_eq_self_iff.mpr v] at p
  have a := (abs_real_inner_le_norm (mat (N-M) z) z).trans
    (mul_le_mul_of_nonneg_right p (norm_nonneg _))
  rw [mat_inner,inner_sub_left,mul_assoc,← sq] at a
  unfold dyad
  linarith only [(abs_le.mp a).1]

theorem sample_lower (big : 600001 ≤ t) (h : ‖N-M‖^2 ≤ invPower t 300755)
    (l : ∀ z ∈ Tᗮ, invPower t 300307*‖z‖^2 ≤ ⟪M,dyad z⟫) :
    ∃ Q : Submodule ℝ F, finrank ℝ Q ≤ t^299864 ∧
      ∀ z ∈ Tᗮ, z ∈ Qᗮ → invPower t 300308*‖z‖^2 ≤ ⟪N,dyad z⟫ := by
  obtain ⟨Q,d,b⟩ := small_singular (X := mat (N-M)) (k := t^299864)
    (invPower_pos big 300308) (by rw [← vec_square,vec_mat]; exact h.trans (sample_rank_budget big))
  refine ⟨Q,d,fun z v w => ?_⟩
  have g := invPower_gain big (by decide : 300307 < 300308) (by norm_num : (2:ℝ) ≤ 600001)
  linarith only [(l z v).trans (small_perturbation b w),mul_le_mul_of_nonneg_right g (sq_nonneg ‖z‖)]

end Sketch
end BGT.Gap.Power.Rotations
