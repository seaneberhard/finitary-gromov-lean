/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianMix

/-! Products of linear forms of a real standard vector, through degree four. The fourth moment computation uses only the sum and difference of two independent copies. -/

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

def twoCoord (x y g : F) := ⟪x,g⟫*⟪y,g⟫
def fourCoord (x y z w g : F) := twoCoord x y g*twoCoord z w g

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem twoCoord_le (x y g : F) : ‖twoCoord x y g‖ ≤ ‖x‖*‖y‖*‖g‖^2 := by
  rw [twoCoord,norm_mul]
  exact (mul_le_mul (norm_inner_le_norm (𝕜 := ℝ) x g) (norm_inner_le_norm (𝕜 := ℝ) y g)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem fourCoord_cont : Continuous (fourCoord x y z w) := by
  unfold fourCoord twoCoord
  fun_prop

theorem twoCoord_int (x y : F) : Integrable (twoCoord x y) (stdGaussian F) :=
  ((gaussPow 2).const_mul (‖x‖*‖y‖)).mono' (by unfold twoCoord; fun_prop)
    (.of_forall fun g => twoCoord_le x y g)

theorem fourCoord_int (x y z w : F) : Integrable (fourCoord x y z w) (stdGaussian F) := by
  refine ((gaussPow 4).const_mul (‖x‖*‖y‖*‖z‖*‖w‖)).mono'
    fourCoord_cont.aestronglyMeasurable (.of_forall fun g => ?_)
  rw [fourCoord,norm_mul]
  exact (mul_le_mul (twoCoord_le x y g) (twoCoord_le z w g) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem fourCoord_smul (x y z w g : F) (a : ℝ) :
    fourCoord x y z w (a • g) = a^4*fourCoord x y z w g := by
  simp only [fourCoord,twoCoord,real_inner_smul_right]
  ring

theorem fourCoord_add (x y z w : F) (h : s^2 = 1) :
    (∫ p, fourCoord x y z w (p.1+s • p.2) ∂twins F) =
      4*∫ g, fourCoord x y z w g ∂stdGaussian F := by
  rw [add_law s fourCoord_cont,h]
  simp_rw [fourCoord_smul,integral_const_mul]
  rw [show √(1+1:ℝ)^4 = 4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,
    Real.sq_sqrt (by norm_num)]; norm_num]

theorem fourCoord_add_int (x y z w : F) (s : ℝ) :
    Integrable (fun p => fourCoord x y z w (p.1+s • p.2)) (twins F) := by
  have h : (1:ℝ)^2+s^2 = (√(1+s^2))^2 := by rw [one_pow,Real.sq_sqrt (by positivity)]
  have j := (fourCoord_int x y z w).const_mul (√(1+s^2)^4)
  have u : Integrable (fun g => fourCoord x y z w (√(1+s^2) • g)) (stdGaussian F) := by
    simp_rw [fourCoord_smul]
    exact j
  simpa only [mixGauss,one_smul] using scaled_int h (by positivity) fourCoord_cont u

end Sketch
end BGT.Gap.Power.Rotations
