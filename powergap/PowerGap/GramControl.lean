/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramEnergy

/-! A weighted Cauchy inequality for mixed Gram matrices and monotonicity under diagonal contractions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

theorem gram_amgm (T : A → C → ℝ) (U : B → C → ℝ) (z : ℝ) :
    2*z*area (pair T U) ≤ mass T + z^2*mass U := by
  rw [pair_area,← mass_flip T,← mass_flip U]
  simp only [mass,area,energy,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    linarith only [sq_nonneg (pair (flip T) (flip T) i j - z * pair (flip U) (flip U) i j)]

theorem mass_le (T : A → B → ℝ) : mass T ≤ (area T)^2 := by
  rw [area,sq,sum_mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_mul_sq_le_sq_mul_sq univ (T i) (T j)

theorem gram_area (T : A → B → ℝ) : energy (fun x : A × B => T x.1 x.2) = area T := by
  rw [energy,Fintype.sum_prod_type]; rfl

theorem scale_area (T : A → B → ℝ) (s : A → ℝ) (p : ∀ a, |s a| ≤ 1) :
    area (fun i j => s i*T i j) ≤ area T := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  change (s i*T i j)^2 ≤ (T i j)^2
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (p i))

theorem mass_scale (T : A → B → ℝ) (s : A → ℝ) (p : ∀ a, |s a| ≤ 1) :
    mass (fun i j => s i*T i j) ≤ mass T := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have g (x) : s x ^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (p x)
  have w (a b) : pair (fun i j => s i*T i j) (fun i j => s i*T i j) a b =
      s a*s b*pair T T a b := by
    simp only [pair,mul_sum,mul_mul_mul_comm (s a) _ (s b)]
  rw [w,mul_pow,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left (sq_nonneg _) (g _)).trans (g _))

theorem mass_scale_col (T : A → B → ℝ) (s : B → ℝ) (p : ∀ a, |s a| ≤ 1) :
    mass (fun i j => s j*T i j) ≤ mass T := by
  rw [← mass_flip,← mass_flip T]
  exact mass_scale _ _ p

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
