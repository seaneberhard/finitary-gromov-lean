/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SecondRegression

/-! The correlation of the centered field splits into its exact quadratic contribution and the correlation of the residual. When one input is a residual the other can be replaced by the bounded original field. -/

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

theorem corr_quadPart (h : SquareField G) (u : r^2+a^2 = 1) (H : F → E) :
    gaussCorr G (quadPart e H) r a =
      (r^2/2)*∫ x, ⟪G x,chaos e (secondArray e H) x⟫ ∂stdGaussian F := by
  have m : gaussCorr G (quadPart e H) r a =
      (1/2:ℝ)*gaussCorr G (chaos e (secondArray e H)) r a := by
    simp only [gaussCorr,corrIntegrand,quadPart,real_inner_smul_right,integral_const_mul]
  rw [m,corr_chaos e h u]
  ring

theorem OrthogonalTail.corr_off (p : OrthogonalTail e G) (c : SquareField H)
    (u : r^2+a^2 = 1) : gaussCorr G (offMean H) r a = gaussCorr G H r a := by
  unfold offMean
  rw [corr_sub p.reg c (.const _) u]
  have w : gaussCorr G (fun _ => gaussMean H) r a = 0 :=
    (pull_avg twins_fst (p.reg.int.inner_const (𝕜 := ℝ) (gaussMean H))).trans (p.constant _)
  rw [w,sub_zero]

theorem OrthogonalTail.corr_higher (p : OrthogonalTail e G) (c : SquareField H)
    (u : r^2+a^2 = 1) :
    gaussCorr G (higher e H) r a = gaussCorr G (offMean H) r a := by
  unfold higher
  rw [corr_sub p.reg c.off (quadPart_square _ _) u,corr_quadPart p.reg u,
    p.chaos_zero,mul_zero,sub_zero]

theorem off_duality (e : OrthonormalBasis I ℝ F) (h : PairInt H) :
    (∫ x, ⟪offMean H x,chaos e (secondArray e H) x⟫ ∂stdGaussian F) =
      arraySq (secondArray e H) := by
  have m : PairInt (offMean H) := h.sub (.constant _)
  rw [chaos_pair e m]
  have q (i j) : secondArray e (offMean H) i j = secondArray e H i j := by
    unfold secondArray offMean
    rw [coeff_sub h (.constant _),coeff_const,sub_zero]
  simp only [q,real_inner_self_eq_norm_sq,arraySq]

theorem corr_split (e : OrthonormalBasis I ℝ F) (h : SquareField H) (b : PairInt H)
    (u : r^2+a^2 = 1) :
    gaussCorr (offMean H) (offMean H) r a = gaussCorr (higher e H) (higher e H) r a+
      (r^2/2)*arraySq (secondArray e H) := by
  have p := higher_tail e h b
  rw [p.corr_higher h u,corr_symm p.reg h.off u]
  unfold higher
  rw [corr_sub h.off h.off (quadPart_square _ _) u,corr_quadPart h.off u,
    off_duality e b,sub_add_cancel]

end Sketch
end BGT.Gap.Power.Rotations
