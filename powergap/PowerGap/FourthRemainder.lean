/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FourthBootstrap

/-! A dimension-free correlation bound for the residual of a bounded even field. This only uses the even shift estimate, exact second moments and conditional independence. -/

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

variable {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [BorelSpace F] [InnerProductSpace ℝ E] in
theorem meanPower_le_one (c : SquareField H) (w : ∀ g, ‖H g‖ ≤ 1) :
    meanPower H ≤ 1 :=
  (integral_mono c.sq (integrable_const (1:ℝ)) (fun g =>
    pow_le_one₀ (norm_nonneg _) (w g))).trans_eq (by simp)

theorem higher_energy (c : Continuous H) (w : ∀ g, ‖H g‖ ≤ 1) :
    meanPower (higher e H) ≤ 1 := by
  have h := SquareField.bounded c w
  exact (tail_energy (higher_tail e h (.bounded c w)) h).trans (meanPower_le_one h w)

theorem raw_fourth (c : Continuous H) (w : ∀ g, ‖H g‖ ≤ 1) (v : ∀ h, H (-h) = H h)
    (u : r^2+a^2 = 1) (p : 0 ≤ a) :
    |gaussCorr (higher e H) (higher e H) r a| ≤ (16*tailCost (higher e H)+32)*r^4 := by
  have t := tailCost_pos (higher e H)
  rw [add_mul]
  rcases le_total (1/2:ℝ) a with m | m
  · refine le_add_of_le_of_nonneg ((tail_approx e c w v u (lt_of_lt_of_le (by norm_num) m)).trans ?_)
      (by positivity)
    rw [div_pow,mul_right_comm (16:ℝ)]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < a^4)).mpr ?_) t
    have q := pow_le_pow_left₀ (by norm_num) m 4
    nlinarith only [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ r^4)]
  · have h := higher_energy e c w
    have k : (1/2:ℝ) ≤ r^2 := by nlinarith only [u,p,m]
    have j := pow_le_pow_left₀ (by norm_num) k 2
    refine le_add_of_nonneg_of_le (by positivity) ?_
    linarith only [j,h,corr_bound (higher_square e (.bounded c w)) u]

theorem higher_fourth (c : Continuous H) (w : ∀ g, ‖H g‖ ≤ 1) (v : ∀ h, H (-h) = H h)
    (u : r^2+a^2 = 1) (p : 0 ≤ a) :
    |gaussCorr (higher e H) (higher e H) r a| ≤ r^4 :=
  fourth_bootstrap (fun _ _ d l => raw_fourth e c w v d l)
    (fun _ _ _ d t => noise_square (higher_square e (.bounded c w)) (higher_energy e c w) d t)
    u p

theorem even_corr (c : Continuous H) (w : ∀ g, ‖H g‖ ≤ 1) (v : ∀ h, H (-h) = H h)
    (u : r^2+a^2 = 1) (p : 0 ≤ a) :
    gaussCorr (offMean H) (offMean H) r a ≤ r^4+(r^2/2)*arraySq (secondArray e H) := by
  rw [corr_split e (.bounded c w) (.bounded c w) u]
  exact add_le_add ((le_abs_self _).trans (higher_fourth e c w v u p)) le_rfl

end Sketch
end BGT.Gap.Power.Rotations
