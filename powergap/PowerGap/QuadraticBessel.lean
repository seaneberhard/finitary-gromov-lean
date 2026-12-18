/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuadraticSquare

/-! Bessel's inequality for the second Gaussian degree, including the normalization on the diagonal entries. -/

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

omit [BorelSpace F] in
theorem quad_duality (a : PairInt H) :
    (∫ g, ⟪H g,chaos e (secondArray e H) g⟫ ∂stdGaussian F) = arraySq (secondArray e H) := by
  rw [chaos_pair e a]
  simp only [real_inner_self_eq_norm_sq,arraySq]

theorem quad_bessel (a : PairInt H) (v : Integrable (fun g => ‖H g‖^2) (stdGaussian F)) :
    arraySq (secondArray e H) ≤ 2*(∫ g, ‖H g‖^2 ∂stdGaussian F) := by
  let L := secondArray e H
  have q : (∫ g, ‖chaos e L g‖^2 ∂stdGaussian F) = 2*arraySq L :=
    chaos_sq e L (secondArray_symm e H)
  have p (g : F) : 4*⟪H g,chaos e L g⟫ ≤ 4*‖H g‖^2+‖chaos e L g‖^2 := by
    have s := sq_nonneg ‖(2:ℝ) • H g-chaos e L g‖
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      real_inner_smul_left] at s
    linarith only [s]
  have b := integral_mono ((chaos_pair_int e a L).const_mul 4)
    (int_add (v.const_mul 4) (chaos_sq_int e L)) p
  rw [integral_add (v.const_mul 4) (chaos_sq_int e L),integral_const_mul,integral_const_mul,
    q] at b
  unfold L at b
  rw [quad_duality e a] at b
  linarith only [b]

theorem quad_unit (c : Continuous H) (b : ∀ g, ‖H g‖ ≤ 1) :
    arraySq (secondArray e H) ≤ 2 := by
  have u (g : F) : ‖H g‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (b g)
  have m : Integrable (fun g => ‖H g‖^2) (stdGaussian F) := by
    refine unit_integrable (c := 1) (by fun_prop) fun g => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact u g
  refine (quad_bessel e (.bounded c b) m).trans (mul_le_of_le_one_right (by norm_num) ?_)
  exact (integral_mono m (integrable_const _) u).trans_eq (by simp)

end Sketch
end BGT.Gap.Power.Rotations
