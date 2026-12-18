/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommonGaussian

/-! Conditional independence and Cauchy–Schwarz compare the correlation at a parameter with the correlation at its square. -/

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

variable [FiniteDimensional ℝ E]

omit [BorelSpace F] in
theorem independent_scalar (m : Integrable J (stdGaussian F))
    (p : Integrable (fun y => ‖J y‖^2) (stdGaussian F)) (x : E) (s : ℝ) :
    2*s*(∫ y, ⟪x,J y⟫ ∂stdGaussian F) ≤
      s^2*‖x‖^2+(∫ w, ⟪J w.1,J w.2⟫ ∂twins F) := by
  have it := square_inner_int (pull_int twins_fst m) (pull_int twins_snd m)
    (pull_int twins_fst p) (pull_int twins_snd p)
  rw [integral_prod _ it,integral_inner m]
  simp_rw [integral_inner m]
  rw [← inner_avg m,real_inner_self_eq_norm_sq]
  have l := sq_nonneg ‖s • x-∫ y, J y ∂stdGaussian F‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left] at l
  linarith only [l]

theorem noise_compare (c : SquareField H) (u : r^2+a^2 = 1) (v : (r^2)^2+b^2 = 1) (s : ℝ) :
    2*s*gaussCorr H H r a ≤ s^2*meanPower H+gaussCorr H H (r^2) b := by
  let V := fun p => pairProduct H (sharedInput r a p)
  have m : Integrable V (triples F) := pull_int (common_law u v) (corr_pair_int c v)
  have y := (corr_int c c u).integral_prod_left
  have z := m.integral_prod_left
  rw [← pair_avg c v (common_law u v),integral_prod _ m,gaussCorr,
    integral_prod _ (corr_int c c u),meanPower,← integral_const_mul,← integral_const_mul,
    ← integral_add (c.sq.const_mul _) z]
  refine integral_mono_ae (y.const_mul _) (int_add (c.sq.const_mul _) z) ?_
  filter_upwards [(pull_int (mix_law u) c.int).prod_right_ae,
    (pull_int (mix_law u) c.sq).prod_right_ae] with x h k
  exact independent_scalar h k (H x) s

theorem noise_square (c : SquareField H) (norm : meanPower H ≤ 1) (u : r^2+a^2 = 1)
    (v : (r^2)^2+b^2 = 1) :
    gaussCorr H H r a ^ 2 ≤ gaussCorr H H (r^2) b := by
  have z := mul_le_of_le_one_right (sq_nonneg (gaussCorr H H r a)) norm
  linarith only [z,noise_compare c u v (gaussCorr H H r a)]

end Sketch
end BGT.Gap.Power.Rotations
