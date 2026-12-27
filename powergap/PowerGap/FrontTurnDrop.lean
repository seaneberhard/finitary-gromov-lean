/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnCov

/-! Move each current error into a position with small mean square outside a common projection. -/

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


theorem tilt_shrink (law : Law E) (ap : 0 ≤ a)
    (q : ∀ x ∈ Qᗮ, ⟪law.mean (tilted P) x,x⟫ ≤ a*‖x‖^2)
    (T : E →L[ℝ] E) :
    law.mean (fun U => ‖vec (tilted P U * Qᗮ.starProjection * T)‖^2) ≤ a*‖vec T‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  simp only [mul_assoc]
  rw [← tilted_average,pair_inner b,mat_vec,mat_vec,vec_norm b,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [real_inner_comm]
  exact (q _ (proj_mem Qᗮ (T (b i)))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (Qᗮ.norm_starProjection_apply_le _) 2) ap)

theorem mean_limit (mp : 0 < μ) (pay : μ*a*b ≤ 1) (bp : 0 < b)
    {x : E} (u : ⟪normalizedTilt law P μ x,x⟫ ≤ a*‖x‖^2) :
    ⟪law.mean (tilted P) x,x⟫ ≤ b⁻¹*‖x‖^2 := by
  rw [normalizedTilt,smul_apply,real_inner_smul_left,inv_mul_le_iff₀ mp,← mul_assoc] at u
  rw [← one_div]
  exact u.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ bp).mpr pay) (sq_nonneg _))

variable [DecidableEq (Rot E)]

theorem turn_pick (one : 1 ∈ D) (word : law.Short D n) (bp : 0 < b)
    (q : ∀ x ∈ Qᗮ, ⟪law.mean (tilted P) x,x⟫ ≤ b⁻¹*‖x‖^2)
    (T : E →L[ℝ] E) :
    ∃ U ∈ D^n, ‖vec (tilted P U * Qᗮ.starProjection * T)‖^2*b ≤ ‖vec T‖^2 := by
  obtain ⟨U,h,e⟩ := short_min one word (fun V => ‖vec (tilted P V * Qᗮ.starProjection * T)‖^2)
  refine ⟨U,h,?_⟩
  rw [mul_comm]
  exact (le_inv_mul_iff₀ bp).mp (e.trans (tilt_shrink law (by positivity) q T))


end Front
end BGT.Gap.Power.Rotations
