/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdPolynomial

/-! Mean square left outside a subspace by the orbit of a displacement. Fourth moments allow a different admissible rotation before sampling. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

def residualAd (law : Law E) (T : Submodule ℝ (E ⊗[ℝ] E)) (X : E ⊗[ℝ] E) : ℝ :=
  law.mean (fun U => ‖Tᗮ.starProjection (adRot U⁻¹ X)‖^2)

omit [FiniteDimensional ℝ E] in
theorem Admissible.product {W : Rot E} (u : Admissible Q J K V)
    (v : Admissible Q J K W) : Admissible Q J K (V*W) := by
  constructor
  · rw [map_mul,← mul_assoc,u.left,mul_assoc,v.left,mul_assoc]
  · rw [map_mul,← mul_assoc,u.right,mul_assoc,v.right,mul_assoc]
  intro x h
  change V (W x) = x
  rw [v.fix x h,u.fix x h]

omit [FiniteDimensional ℝ E] in
theorem Admissible.inverse (u : Admissible Q J K V) : Admissible Q J K V⁻¹ := by
  have f (A : E →L[ℝ] E) (h : A * op V = op V * A) : A * op V⁻¹ = op V⁻¹ * A := by
    have e := congrArg (fun X => op V⁻¹ * X * op V⁻¹) h.symm
    simp only [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at e
    simpa only [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] using e
  refine ⟨f J u.left,f K u.right,fun x hx => ?_⟩
  change V.symm x = x
  exact V.symm_apply_eq.mpr (u.fix x hx).symm

theorem residual_rotate (lawtest : MomentLaw law t Q J K)
    (ord : 4 ≤ momentOrder t (finrank ℝ E)) (x : ‖X‖ ≤ 1) (v : Admissible Q J K V)
    (T : Submodule ℝ (E ⊗[ℝ] E)) :
    residualAd law T (adRot V X) ≤ residualAd law T X +
      (dR Tᗮ*dR E^6)*(tower t 1164810)⁻¹ := by
  have h := (abs_le.mp (lawtest.poly v.inverse ord (polynomial_projection Tᗮ x))).2
  change law.mean (fun U => ‖Tᗮ.starProjection (adRot (V⁻¹ * U)⁻¹ X)‖^2)
    - residualAd law T X ≤ _ at h
  simp only [mul_inv_rev,inv_inv,map_mul] at h
  exact (sub_le_iff_le_add'.mp h)

theorem residual_sub (law : Law E) (T : Submodule ℝ (E ⊗[ℝ] E))
    (X Y : E ⊗[ℝ] E) :
    residualAd law T (X-Y) ≤ 2*residualAd law T X + 2*residualAd law T Y := by
  unfold residualAd Law.mean
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  simp only [smul_eq_mul,map_sub]
  have h (x y : E ⊗[ℝ] E) : ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    linarith only [sq_nonneg (‖x‖-‖y‖)]
  refine (mul_le_mul_of_nonneg_left (h _ _) (law.pos i hi)).trans_eq ?_
  ring

end Sketch
end BGT.Gap.Power.Rotations
