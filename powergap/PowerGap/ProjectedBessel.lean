/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdResidual

/-! An orthogonal family of equal norms cannot lie close in mean square to a smaller space of half the dimension. -/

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

variable {I : Type} [Fintype I] {f : I → E ⊗[ℝ] E}

theorem project_bessel {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {g : I → F} (S : Submodule ℝ F)
    (n : ∀ i, ‖g i‖ = r) (ort : ∀ i j, i ≠ j → ⟪g i,g j⟫ = 0) :
    (∑ i, ‖S.starProjection (g i)‖^2) ≤ dR S * r^2 := by
  by_cases z : r = 0
  · have h (i) : g i = 0 := norm_eq_zero.mp ((n i).trans z)
    simp [h,z]
  let u := fun i => r⁻¹ • g i
  have on : Orthonormal ℝ u := by
    constructor
    · intro i
      have p : 0 ≤ r := (norm_nonneg _).trans_eq (n i)
      rw [show u i = r⁻¹ • g i from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p),n i,
        inv_mul_cancel₀ z]
    intro i j ne
    rw [show u i = r⁻¹ • g i from rfl,show u j = r⁻¹ • g j from rfl,real_inner_smul_left,
      real_inner_smul_right,ort i j ne,mul_zero,mul_zero]
  have b (x : F) (h : ‖x‖ = 1) : ∑ i, ⟪g i,x⟫^2 ≤ r^2 := by
    have p := mul_le_mul_of_nonneg_left (on.sum_inner_products_le (s := univ) x) (sq_nonneg r)
    rw [h,one_pow,mul_one,mul_sum] at p
    refine le_trans ?_ p
    refine sum_le_sum fun i _ => le_of_eq ?_
    rw [Real.norm_eq_abs,sq_abs,← mul_pow,← real_inner_smul_left,
      show r • u i = g i by exact smul_inv_smul₀ z _]
  simp_rw [project_norm_formula S]
  rw [sum_comm]
  have s := sum_le_sum (s := univ) fun i _ =>
    b ((stdOrthonormalBasis ℝ S) i) ((stdOrthonormalBasis ℝ S).orthonormal.norm_eq_one i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,dR] using s

theorem residual_balance (law : Law E) (T : Submodule ℝ (E ⊗[ℝ] E)) (X : E ⊗[ℝ] E) :
    residualAd law T X +
      law.mean (fun U => ‖T.starProjection (adRot U⁻¹ X)‖^2) = ‖X‖^2 := by
  rw [residualAd,add_comm,← Law.mean_add]
  simp_rw [← norm_sq_eq_add_norm_sq_starProjection,LinearIsometryEquiv.norm_map,Law.mean_const]

theorem residual_bessel (n : ∀ i, ‖f i‖ = r) (ort : ∀ i j, i ≠ j → ⟪f i,f j⟫ = 0)
    (bound : ∀ i, residualAd law T (f i) ≤ ε)
    (dim : 2 * finrank ℝ T < Fintype.card I) :
    r^2 ≤ 2 * ε := by
  let g := fun i (U : Rot E) => ‖T.starProjection (adRot U⁻¹ (f i))‖^2
  have h (i) : r^2 - ε ≤ law.mean (g i) := by
    have p := residual_balance law T (f i)
    rw [n i] at p
    exact sub_le_iff_le_add'.mpr (p.ge.trans (add_le_add (bound i) le_rfl))
  have e : ∑ i, law.mean (g i) ≤ dR T * r^2 := by
    rw [← expect_sum]
    apply Law.mean_le
    intro U
    exact project_bessel (g := fun i => adRot U⁻¹ (f i)) T
      (fun i => (LinearIsometryEquiv.norm_map _ _).trans (n i))
      (fun i j ne => ((adRot U⁻¹).inner_map_map _ _).trans (ort i j ne))
  have p := (sum_le_sum (s := univ) fun i _ => h i).trans e
  rw [sum_const,card_univ,nsmul_eq_mul] at p
  have c : 2 * dR T < Fintype.card I := by unfold dR; exact_mod_cast dim
  have pos : 0 < (Fintype.card I:ℝ) := (by unfold dR; positivity : 0 ≤ 2*dR T).trans_lt c
  apply le_of_mul_le_mul_left _ pos
  linarith only [p,mul_le_mul_of_nonneg_right c.le (sq_nonneg r)]

end Sketch
end BGT.Gap.Power.Rotations
