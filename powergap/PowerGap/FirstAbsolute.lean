/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WickIdentity

/-! The first absolute Gaussian moment bounds the squared length of every vector of norm at most two. These rough constants suffice for the exponential tilt. -/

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
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem gauss_four_eq (x : F) : (∫ g, ⟪x,g⟫^4 ∂stdGaussian F) = 3*‖x‖^4 := by
  simp_rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq]
  refine (wick4 x x x x).trans ?_
  rw [real_inner_self_eq_norm_sq]
  ring

theorem gauss_four_int (x : F) : Integrable (fun g => ⟪x,g⟫^4) (stdGaussian F) := by
  simp_rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq]
  exact fourCoord_int x x x x

theorem gauss_linear_int (x : F) : Integrable (fun g => ⟪x,g⟫) (stdGaussian F) :=
  IsGaussian.integrable_id.const_inner x

theorem gauss_linear (x : F) : (∫ g, ⟪x,g⟫ ∂stdGaussian F) = 0 := by
  change (∫ g, ⟪x,id g⟫ ∂stdGaussian F) = 0
  rw [integral_inner IsGaussian.integrable_id]
  simp only [id_eq,integral_id_stdGaussian,inner_zero_right]

theorem gauss_abs_int (x : F) : Integrable (fun g => |⟪x,g⟫|) (stdGaussian F) :=
  (gauss_linear_int x).abs

theorem absolute_lower_scalar (a : ℝ) : 16*a^2 ≤ 64*|a|+a^4 := by
  rcases le_total |a| 4 with h|h
  · have j := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    rw [← sq,sq_abs] at j
    linarith only [j,sq_nonneg (a^2)]
  · have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h 2
    rw [sq_abs] at v
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg a),abs_nonneg a]

theorem gauss_abs (hx : ‖x‖ ≤ 2) :
    ‖x‖^2 ≤ 16 * ∫ g, |⟪x,g⟫| ∂stdGaussian F := by
  have a := (gauss_coord_int x).const_mul 16
  have b := (gauss_abs_int x).const_mul 64
  have c := gauss_four_int x
  have u := integral_mono a (int_add b c) fun g => absolute_lower_scalar ⟪x,g⟫
  rw [integral_add b c,integral_const_mul,integral_const_mul,gauss_sq,gauss_four_eq] at u
  linarith only [u,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg ‖x‖)]

end Sketch
end BGT.Gap.Power.Rotations
