/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IncidentSquare

/-! Expand the covariance for a pair index as a sum of squared incident sums plus a diagonal term. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

omit [FiniteDimensional ℝ E] in
theorem pair_covariance (v : SlotPair I → E) :
    625*(∑ p, ∑ q, paintCov p.val q.val*⟪v p,v q⟫) =
      4*(∑ i, ‖∑ p ∈ incident i, v p‖^2) + 16*∑ p, ‖v p‖^2 := by
  rw [← incident_square,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_sum,← mul_assoc,incident_cov,add_mul,sum_add_distrib,ite_mul,zero_mul]
  rw [sum_ite_eq,ite_eq_left (mem_univ p),real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] in
theorem incident_variance {B : SlotPair I → E →L[ℝ] E} (p : PosFamily B 1)
    (x : E) (one : ‖x‖ = 1) (e : (∑ i, B i) x = δ • x) (dp : 0 ≤ δ) (tp : 1 ≤ θ)
    (cap : ∀ i, ‖∑ a ∈ incident i, B a x‖^2 ≤ θ*∑ a ∈ incident i, ⟪B a x,x⟫) :
    ∑ a, ∑ b, paintCov a.val b.val*⟪B a x,B b x⟫ ≤ θ*δ := by
  have a := sum_le_sum (s := univ) fun i _ => cap i
  rw [← mul_sum,incident_sum,← sum_inner,← sum_apply,e,real_inner_smul_left,
    real_inner_self_eq_norm_sq,one,one_pow,mul_one] at a
  have b := p.energy one e
  have c := pair_covariance (fun a => B a x)
  linarith only [c,a,b,mul_le_mul_of_nonneg_right tp dp,dp]

end Sketch
end BGT.Gap.Power.Rotations
