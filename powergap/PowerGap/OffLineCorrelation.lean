/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseMatrix
public import PowerGap.EvaluationWeights
public import PowerGap.TraceFit

/-! A lower bound on a mixed entry obtained by two independent rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open TensorProduct

variable {a c : E} {h : ℝ} {μ : Law E}

theorem drawn_gram (μ : Law E) (a : E) :
    ‖a‖^4 ≤ (finrank ℝ E:ℝ)*twoDraw μ
      (fun R S => ⟪R.symm a,S.symm a⟫^2) := by
  let v (R : Rot E) := R.symm a ⊗ₜ[ℝ] R.symm a
  let T := μ.mean v
  let O := vec (1 : E →L[ℝ] E)
  have d : ⟪T,O⟫ = ‖a‖^2 := by
    rw [show T = μ.mean v from rfl, Law.mean_inner]
    have e (R : Rot E) : ⟪v R,O⟫ = ‖a‖^2 := by
      refine (real_inner_comm O (v R)).trans ?_
      unfold v O
      rw [← mat_inner,mat_vec,one_apply_eq_self,
        real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
    simp_rw [e]
    exact μ.mean_const _
  have g : ‖T‖^2 = twoDraw μ (fun R S => ⟪R.symm a,S.symm a⟫^2) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold T twoDraw
    rw [Law.mean_inner]
    have e (R : Rot E) : ⟪v R,μ.mean v⟫ =
        μ.mean (fun S => ⟪R.symm a,S.symm a⟫^2) := by
      refine (real_inner_comm (μ.mean v) (v R)).trans ?_
      rw [Law.mean_inner]
      unfold v
      simp only [inner_tmul,real_inner_comm _ (R.symm a),sq]
    simp_rw [e]
  have w := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) T O) 2
  rw [Real.norm_eq_abs,sq_abs,d,mul_pow _ _ 2,g,show ‖O‖^2 = (finrank ℝ E:ℝ) from vec_id_sq,mul_comm] at w
  rwa [← pow_mul] at w

omit [FiniteDimensional ℝ E] in
theorem two_draw_le (μ : Law E) {f g : Rot E → Rot E → ℝ}
    (h : ∀ R ∈ μ.atoms, ∀ S ∈ μ.atoms, f R.2 S.2 ≤ g R.2 S.2) :
    twoDraw μ f ≤ twoDraw μ g := by
  simp only [twoDraw,Law.mean,smul_eq_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h i hi j hj) (μ.pos j hj)) (μ.pos i hi)

theorem gram_cross (μ : Law E) (na : ‖a‖ ≤ h) (cl : ‖a+c‖ ≤ h^2) :
    ‖a‖^4 ≤ (finrank ℝ E:ℝ)*(2*twoDraw μ (fun R S => ⟪R.symm a,S.symm c⟫^2)+2*h^6) := by
  have hp := (norm_nonneg a).trans na
  refine (drawn_gram μ a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let f (R S : Rot E) := 2*⟪R.symm a,S.symm c⟫^2+2*h^6
  have b (R S : Rot E) : ⟪R.symm a,S.symm a⟫^2 ≤ f R S := by
    have t := norm_inner_le_norm (𝕜 := ℝ) (R.symm a) (S.symm (a+c))
    rw [Real.norm_eq_abs, R.symm.norm_map, S.symm.norm_map] at t
    have u := t.trans (mul_le_mul na cl (by positivity) hp)
    rw [map_add,inner_add_right] at u
    have j := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at j
    unfold f
    nlinarith only [j,sq_nonneg (⟪R.symm a,S.symm a⟫+2*⟪R.symm a,S.symm c⟫)]
  refine (two_draw_le (g := f) μ (fun R _ S _ => b R.2 S.2)).trans_eq ?_
  have l (Z : Rot E → ℝ) :
      μ.mean (fun X => 2*Z X+2*h^6) = 2*μ.mean Z + 2*h^6 := by
    rw [Law.mean_add,Law.mean_const]
    simp only [Law.mean,smul_eq_mul,mul_sum,mul_left_comm (2:ℝ)]
  unfold f twoDraw
  simp_rw [l]

end Sketch
end BGT.Gap.Power.Rotations
