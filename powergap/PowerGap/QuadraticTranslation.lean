/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EvenShift

/-! Expanding the translation polynomial in orthonormal coordinates identifies its pairing with the same quadratic array that occurs in the fourth trace estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {x y : F} {H : F → E}

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem centered_basis (x h : F) :
    centeredPair x x h =
      ∑ i, ∑ j, twoCoord (e i) (e j) x*centeredPair (e i) (e j) h := by
  have eq : centeredPair (∑ i, ⟪e i,x⟫ • e i) (∑ i, ⟪e i,x⟫ • e i) h =
      centeredPair x x h := by rw [e.sum_repr']
  rw [← eq]
  simp only [centeredPair,twoCoord,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,Finset.sum_mul,Finset.mul_sum]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (e i) (e j)]
  ring

omit [BorelSpace F] [FiniteDimensional ℝ E] in
theorem coeff_diagonal (p : PairInt H) (x : F) :
    coefficient H x x = quadEval e (secondArray e H) x := by
  unfold coefficient quadEval secondArray
  simp only [centered_basis e x,sum_smul,mul_smul]
  have m (i j) : Integrable
      (fun g => twoCoord (e i) (e j) x • centeredPair (e i) (e j) g • H g) (stdGaussian F) :=
    (p _ _).smul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => m i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => m i j)]
  simp only [integral_smul,coefficient]

omit [BorelSpace F] in
theorem integrated_poly (p : PairInt H) (m : Integrable H (stdGaussian F))
    (v : E) (x : F) (a : ℝ) :
    (∫ h, (1+a*centeredPair x x h)*⟪v,H h⟫ ∂stdGaussian F) =
      ⟪v,∫ h, H h ∂stdGaussian F⟫ + a*⟪v,quadEval e (secondArray e H) x⟫ := by
  have q (h) : centeredPair x x h*⟪v,H h⟫ = ⟪v,centeredPair x x h • H h⟫ :=
    (real_inner_smul_right _ _ _).symm
  simp only [add_mul,one_mul,mul_assoc,q]
  rw [integral_add (m.const_inner v)
    (((p x x).const_inner (𝕜 := ℝ) v).const_mul a),integral_const_mul,integral_inner m,
    integral_inner (p x x),← coeff_diagonal e p]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
