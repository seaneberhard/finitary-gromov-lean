/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianKernel

/-! Centered quadratic forms are eigenfunctions of Gaussian averaging. The proof uses a direct expansion in the two inputs. -/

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

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem centered_mix (u : r^2+a^2 = 1) (x y g h : F) :
    centeredPair x y (r • g+a • h) =
      r^2*centeredPair x y g+a^2*centeredPair x y h+
      (r*a*⟪x,g⟫)*⟪y,h⟫+(r*a*⟪y,g⟫)*⟪x,h⟫ := by
  simp only [centeredPair,twoCoord,inner_add_right,real_inner_smul_right]
  linear_combination ⟪x,y⟫*u

theorem centered_mix_int (u : r^2+a^2 = 1) (x y g : F) :
    Integrable (fun h => centeredPair x y (r • g+a • h)) (stdGaussian F) := by
  simp_rw [centered_mix u]
  exact int_add (int_add (int_add (integrable_const _) ((centered_int _ _).const_mul _))
    ((gauss_linear_int _).const_mul _)) ((gauss_linear_int _).const_mul _)

theorem centered_mix_avg (u : r^2+a^2 = 1) (x y g : F) :
    (∫ h, centeredPair x y (r • g+a • h) ∂stdGaussian F) = r^2*centeredPair x y g := by
  have s := integrable_const (μ := stdGaussian F) (r^2*centeredPair x y g)
  have v := (centered_int x y).const_mul (a^2)
  have m := (gauss_linear_int y).const_mul (r*a*⟪x,g⟫)
  have n := (gauss_linear_int x).const_mul (r*a*⟪y,g⟫)
  simp_rw [centered_mix u]
  rw [integral_add (int_add (int_add s v) m) n,integral_add (int_add s v) m,integral_add s v]
  simp [integral_const_mul,gauss_linear,centered_mean]

theorem chaos_mix_int (u : r^2+a^2 = 1) (L : I → I → E) (g : F) :
    Integrable (fun h => chaos e L (r • g+a • h)) (stdGaussian F) := by
  simp only [chaos_eq]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (centered_mix_int u _ _ _).smul_const _

variable [FiniteDimensional ℝ E]

theorem chaos_mix_avg (u : r^2+a^2 = 1) (L : I → I → E) (g : F) :
    (∫ h, chaos e L (r • g+a • h) ∂stdGaussian F) = r^2 • chaos e L g := by
  simp only [chaos_eq,smul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (centered_mix_int u (e i) (e j) g).smul_const (L i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (centered_mix_int u (e i) (e j) g).smul_const (L i j))]
  simp only [integral_smul_const,centered_mix_avg u,smul_smul]

theorem corr_chaos (h : SquareField G) (u : r^2+a^2 = 1) (L : I → I → E) :
    gaussCorr G (chaos e L) r a =
      r^2*∫ x, ⟪G x,chaos e L x⟫ ∂stdGaussian F := by
  rw [corr_iterated h (chaos_square _ _) u,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [integral_inner (chaos_mix_int e u L x),chaos_mix_avg e u,real_inner_smul_right]

end Sketch
end BGT.Gap.Power.Rotations
