/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrthogonalTests

/-! A symmetric Gaussian correlation form for two functions of a standard vector. -/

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

def corrIntegrand (G H : F → E) (r a : ℝ) (p : F × F) :=
  ⟪G p.1,H (mixGauss r a p)⟫

def gaussCorr (G H : F → E) (r a : ℝ) :=
  ∫ p, corrIntegrand G H r a p ∂twins F

theorem corr_int (h : SquareField G) (k : SquareField H) (u : r^2+a^2 = 1) :
    Integrable (corrIntegrand G H r a) (twins F) :=
  h.cross k twins_fst (mix_law u)

theorem corr_iterated (h : SquareField G) (k : SquareField H) (u : r^2+a^2 = 1) :
    gaussCorr G H r a =
      ∫ x, ∫ y, ⟪G x,H (r • x+a • y)⟫ ∂stdGaussian F ∂stdGaussian F :=
  integral_prod _ (corr_int h k u)

theorem corr_sub (h : SquareField G) (k : SquareField H) (l : SquareField J)
    (u : r^2+a^2 = 1) :
    gaussCorr G (fun x => H x-J x) r a = gaussCorr G H r a-gaussCorr G J r a := by
  unfold gaussCorr
  rw [← integral_sub (corr_int h k u) (corr_int h l u)]
  simp only [corrIntegrand,inner_sub_right]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem mix_reflection (u : r^2+a^2 = 1) (p : F × F) :
    mixGauss r a (linearPair r a a (-r) p) = p.1 := by
  simp only [linearPair,mixGauss,smul_add,smul_smul,smul_neg,neg_smul]
  conv => rhs; rw [← one_smul ℝ p.1,← u]
  rw [sq,sq,add_smul,mul_comm r a]
  abel

theorem corr_symm (h : SquareField G) (k : SquareField H) (u : r^2+a^2 = 1) :
    gaussCorr G H r a = gaussCorr H G r a := by
  have p : MeasurePreserving (linearPair r a a (-r)) (twins F) (twins F) :=
    ⟨linearPair_cont.measurable,gaussian_rot F u (by linarith only [u]) (by ring)⟩
  unfold gaussCorr
  rw [← pull_avg p (corr_int h k u)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ⟪G (mixGauss r a x),H (mixGauss r a (linearPair r a a (-r) x))⟫ =
    ⟪H x.1,G (mixGauss r a x)⟫
  rw [mix_reflection u,real_inner_comm]

omit [BorelSpace F] in
theorem corr_one (p : SquareField H) : gaussCorr H H 1 0 = meanPower H := by
  simp only [gaussCorr,corrIntegrand,mixGauss,one_smul,zero_smul,add_zero,
    real_inner_self_eq_norm_sq]
  exact pull_avg twins_fst p.sq

theorem corr_bound (p : SquareField H) (u : r^2+a^2 = 1) :
    |gaussCorr H H r a| ≤ 2*meanPower H := by
  have l := pull_int twins_fst p.sq
  have m := pull_int (mix_law u) p.sq
  rw [gaussCorr,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (corr_int p p u).norm (int_add l m) (fun _ => inner_two _ _)).trans_eq ?_)
  rw [integral_add l m,pull_avg twins_fst p.sq,pull_avg (mix_law u) p.sq,two_mul]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
