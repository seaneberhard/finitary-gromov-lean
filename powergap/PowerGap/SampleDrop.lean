/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceCost

/-! A spectral cut of the observed covariance gives a common exceptional space. Only that space needs a square record. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap Submodule

set_option exponentiation.threshold 25000000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E}
  {I A M : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype M]

theorem sample_symm (u : I → Table M A) (v : (I → A) → E) :
    (mat (sampled u v)).toLinearMap.IsSymmetric := by
  have w (x y : I → A) : weight u (x,y) = weight u (y,x) := by
    unfold weight gram
    exact prod_congr rfl fun i _ => by simp only [mul_comm]
  intro x y
  change ⟪mat (sampled u v) x,y⟫ = ⟪x,mat (sampled u v) y⟫
  rw [real_inner_comm _ x,mat_inner,mat_inner]
  simp only [sampled,mix,Fintype.sum_prod_type,sum_inner,real_inner_smul_left,pairs,inner_tmul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [w,mul_comm ⟪v k,y⟫]

theorem defect_symm (u : I → Table M A) (v : (I → A) → E) :
    (defect (sampled u v)).toLinearMap.IsSymmetric := by
  intro x y
  have q : ⟪mat (sampled u v) x,y⟫ = ⟪x,mat (sampled u v) y⟫ := sample_symm u v x y
  change ⟪x-(finrank ℝ E : ℝ) • mat (sampled u v) x,y⟫ =
    ⟪x,y-(finrank ℝ E : ℝ) • mat (sampled u v) y⟫
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,q]

theorem discarded (big : 6000001 ≤ t) (symm : D.toLinearMap.IsSymmetric)
    (small : ‖vec D‖^2 * power t 516 ≤ (finrank ℝ E : ℝ)) :
    ∃ P : Submodule ℝ E, finrank ℝ P * t^488 ≤ finrank ℝ E ∧
      ‖D*Pᗮ.starProjection‖ ≤ 1/100000 := by
  obtain ⟨b,a,d⟩ := exists_diagonal symm
  let s : Finset (Fin (finrank ℝ E)) := {i | 1/100000 < |a i|}
  have lim : (s.card:ℝ)*(1/100000:ℝ)^2 ≤ ‖vec D‖^2 := by
    rw [vec_norm b]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => sq_nonneg ‖D (b i)‖))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [d.eval,norm_smul,Real.norm_eq_abs,b.orthonormal.norm_eq_one,mul_one]
    exact pow_le_pow_left₀ (by norm_num) ((mem_filter.mp hi).2.le) _
  refine ⟨axis b s,?_,?_⟩
  · have m : power t 488 * (100000:ℝ)^2 ≤ power t 516 := by
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by norm_num)
        ((by norm_num : (100000:ℝ) ≤ 6000001).trans (power_big big 1 le_rfl)) 2))
        (power_pos big _).le).trans ?_
      rw [sq,power_mul,power_mul]
      exact power_mono big (by decide)
    rw [axis_rank]
    have z : (s.card:ℝ) * power t 488 ≤ (finrank ℝ E:ℝ) := by
      refine le_trans ?_ small
      linarith only [mul_le_mul_of_nonneg_right lim (power_pos big 516).le,
        mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) s.card)]
    unfold power at z
    exact_mod_cast z
  have k := d.residual s 0 (show (0:ℝ) ≤ 1/100000 by norm_num)
    (fun i h => by simpa [s] using h)
  rw [zero_smul,sub_zero] at k
  rwa [← adjoint.norm_map,transpose_mul,proj_adj,d.adj]

end Sketch
end BGT.Gap.Power.Rotations
