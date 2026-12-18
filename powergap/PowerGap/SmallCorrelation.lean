/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CorrelationSplit

/-! The even Gaussian shift polynomial integrates to zero against the residual. This first bound is allowed to depend on the field and the ambient dimension. -/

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

def tailCost (G : F → E) := ∫ x, ‖x‖^4*‖G x‖ ∂stdGaussian F

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace F] in
theorem tailCost_pos (G : F → E) : 0 ≤ tailCost G := integral_nonneg fun _ => by positivity

theorem OrthogonalTail.approx (p : OrthogonalTail e G) (c : Continuous H)
    (b : ∀ h, ‖H h‖ ≤ 1) (ev : ∀ h, H (-h) = H h) (u : r^2+a^2 = 1) (pa : 0 < a) :
    |gaussCorr G H r a| ≤ (r/a)^4*tailCost G := by
  let v := gaussMean (scaledField a H)
  let L := secondArray e (scaledField a H)
  let s := (r/a)^2/2
  let X := fun x => ∫ y, ⟪G x,H (r • x+a • y)⟫ ∂stdGaussian F
  let Y := fun x => ⟪G x,v⟫+s*⟪G x,quadEval e L x⟫
  have m : Integrable X (stdGaussian F) :=
    (corr_int p.reg (.bounded c b) u).integral_prod_left
  have j := p.reg.int.inner_const (𝕜 := ℝ) v
  have k := (p.quad_int L).const_mul s
  have n : Integrable Y (stdGaussian F) := int_add j k
  have zero : (∫ x, Y x ∂stdGaussian F) = 0 := by
    unfold Y
    rw [integral_add j k,p.constant,integral_const_mul,p.quad_zero,mul_zero,zero_add]
  have eq : gaussCorr G H r a = ∫ x, X x-Y x ∂stdGaussian F := by
    rw [integral_sub m n,zero,sub_zero]
    exact corr_iterated p.reg (.bounded c b) u
  rw [eq,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (int_sub m n).norm (p.reg.fourth.const_mul ((r/a)^4)) fun x => ?_).trans_eq ?_)
  · exact conditional_approx e c b ev x (G x) pa
  · rw [integral_const_mul]
    rfl

theorem tail_approx (e : OrthonormalBasis I ℝ F) (c : Continuous H)
    (b : ∀ h, ‖H h‖ ≤ 1) (ev : ∀ h, H (-h) = H h) (u : r^2+a^2 = 1) (pa : 0 < a) :
    |gaussCorr (higher e H) (higher e H) r a| ≤ (r/a)^4*tailCost (higher e H) := by
  have d := SquareField.bounded c b
  have p := higher_tail e d (.bounded c b)
  rw [p.corr_higher d u,p.corr_off d u]
  exact p.approx c b ev u pa

end Sketch
end BGT.Gap.Power.Rotations
