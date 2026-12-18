/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ForcedEnergy

/-! The fourth moment of the Gaussian radius and the exact variance of its square. These control both radial clipping errors. -/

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

theorem wick_two (x y : F) : (∫ g, ⟪x,g⟫^2*⟪y,g⟫^2 ∂stdGaussian F) =
    ‖x‖^2*‖y‖^2+2*⟪x,y⟫^2 := by
  simp_rw [sq]
  refine (wick4 x x y y).trans ?_
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  ring

theorem wick_two_int (x y : F) : Integrable (fun g => ⟪x,g⟫^2*⟪y,g⟫^2) (stdGaussian F) := by
  simp_rw [sq]
  exact fourCoord_int _ _ _ _

theorem gauss_axis_radial (x : F) :
    (∫ g, ⟪x,g⟫^2*‖g‖^2 ∂stdGaussian F) = ‖x‖^2*(dR F+2) := by
  let e := stdOrthonormalBasis ℝ F
  simp_rw [← parseval_real e,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => wick_two_int _ (e i))]
  simp only [wick_two,e.orthonormal.norm_eq_one,one_pow,mul_one,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,e.sum_sq_inner_right]
  simp_rw [real_inner_comm _ x,parseval_real,dR]
  ring

theorem gauss_axis_radial_int (x : F) :
    Integrable (fun g => ⟪x,g⟫^2*‖g‖^2) (stdGaussian F) := by
  let e := stdOrthonormalBasis ℝ F
  simp_rw [← parseval_real e,Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => wick_two_int _ _

theorem gauss_radius_four :
    (∫ g : F, ‖g‖^4 ∂stdGaussian F) = dR F*(dR F+2) := by
  let e := stdOrthonormalBasis ℝ F
  have w (g : F) : ‖g‖^4 = ∑ i, ⟪e i,g⟫^2*‖g‖^2 := by
    rw [← Finset.sum_mul,parseval_real]
    ring
  simp_rw [w]
  rw [integral_finsetSum _ (fun i _ => gauss_axis_radial_int _)]
  simp [gauss_axis_radial,e.orthonormal.norm_eq_one,dR]
  ring

theorem gauss_radius_var :
    (∫ g : F, (‖g‖^2-dR F)^2 ∂stdGaussian F) = 2*dR F := by
  have y (g : F) : (‖g‖^2-dR F)^2 = ‖g‖^4-2*dR F*‖g‖^2+dR F^2 := by ring
  have a := gaussPow (F := F) 4
  have b := (gaussPow (F := F) 2).const_mul (2*dR F)
  simp_rw [y]
  rw [integral_add (int_sub a b) (integrable_const _),integral_sub a b,integral_const_mul,
    gauss_radius_four,gaussNormSq,integral_const,probReal_univ,one_smul]
  ring

theorem gauss_radius_var_int : Integrable (fun g : F => (‖g‖^2-dR F)^2) (stdGaussian F) := by
  have y (g : F) : (‖g‖^2-dR F)^2 = ‖g‖^4-2*dR F*‖g‖^2+dR F^2 := by ring
  simp_rw [y]
  exact int_add (int_sub (gaussPow _) ((gaussPow _).const_mul _)) (integrable_const _)

end Sketch
end BGT.Gap.Power.Rotations
