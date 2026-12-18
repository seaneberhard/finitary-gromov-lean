/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.HigherPart

/-! A residual has zero pairing with every affine combination of a constant and a quadratic form. It has energy at most that of its original field. -/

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
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b r s : ℝ} {G H J : F → E}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {I : Type} [Fintype I] {e : OrthonormalBasis I ℝ F}

variable [FiniteDimensional ℝ E]

omit [BorelSpace F] in
theorem OrthogonalTail.constant (p : OrthogonalTail e G) (v : E) :
    (∫ g, ⟪G g,v⟫ ∂stdGaussian F) = 0 := by
  rw [← inner_avg p.reg.int]
  exact (congrArg (fun w => ⟪w,v⟫) p.centered).trans (inner_zero_left _)

omit [BorelSpace F] in
theorem OrthogonalTail.chaos_zero (p : OrthogonalTail e G) (L : I → I → E) :
    (∫ g, ⟪G g,chaos e L g⟫ ∂stdGaussian F) = 0 := by
  rw [chaos_pair e p.pair]
  simp only [p.coeffs,inner_zero_left,sum_const_zero]

omit [BorelSpace F] [FiniteDimensional ℝ E] in
theorem OrthogonalTail.quad_int (p : OrthogonalTail e G) (L : I → I → E) :
    Integrable (fun g => ⟪G g,quadEval e L g⟫) (stdGaussian F) := by
  have h (g : F) : quadEval e L g = chaos e L g+diagonalSum L := by rw [chaos,sub_add_cancel]
  simp only [h,inner_add_right]
  exact int_add (chaos_pair_int e p.pair L) (p.reg.int.inner_const _)

omit [BorelSpace F] in
theorem OrthogonalTail.quad_zero (p : OrthogonalTail e G) (L : I → I → E) :
    (∫ g, ⟪G g,quadEval e L g⟫ ∂stdGaussian F) = 0 := by
  have h (g : F) : quadEval e L g = chaos e L g+diagonalSum L := by rw [chaos,sub_add_cancel]
  simp only [h,inner_add_right]
  rw [integral_add (chaos_pair_int e p.pair L) (p.reg.int.inner_const _),p.chaos_zero,
    p.constant,add_zero]

omit [BorelSpace F] in
theorem tail_energy_pair (p : OrthogonalTail e (higher e H)) (c : SquareField H) :
    meanPower (higher e H) = ∫ x, ⟪higher e H x,H x⟫ ∂stdGaussian F := by
  let G := higher e H
  have m : SquareField G := p.reg
  have u (x) : ‖G x‖^2 = ⟪G x,offMean H x⟫-(1/2:ℝ)*⟪G x,chaos e (secondArray e H) x⟫ := by
    rw [← real_inner_smul_right,← inner_sub_right]
    exact (real_inner_self_eq_norm_sq (G x)).symm
  change (∫ x, ‖G x‖^2 ∂stdGaussian F) = _
  simp_rw [u]
  rw [integral_sub (square_inner_int m.int c.off.int m.sq c.off.sq)
    ((chaos_pair_int e p.pair _).const_mul _),integral_const_mul,p.chaos_zero,mul_zero,sub_zero]
  simp only [offMean,inner_sub_right]
  rw [integral_sub (square_inner_int m.int c.int m.sq c.sq) (m.int.inner_const _),
    p.constant,sub_zero]

omit [BorelSpace F] in
theorem tail_energy (p : OrthogonalTail e (higher e H)) (c : SquareField H) :
    meanPower (higher e H) ≤ meanPower H := by
  have m := p.reg
  have v := integral_nonneg (μ := stdGaussian F)
    (fun g => sq_nonneg ‖higher e H g-H g‖)
  simp only [norm_sub_sq_real] at v
  have a := (square_inner_int m.int c.int m.sq c.sq).const_mul 2
  rw [integral_add (int_sub m.sq a) c.sq,integral_sub m.sq a,integral_const_mul,
    ← tail_energy_pair p c] at v
  unfold meanPower at *
  linarith only [v]

end Sketch
end BGT.Gap.Power.Rotations
