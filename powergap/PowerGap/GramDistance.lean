/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramControl

/-! The Gram map has Lipschitz constant two on the unit ball for the Frobenius norm. -/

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


theorem pair_distance (T : A → C → ℝ) (U : B → C → ℝ) :
    area (pair T U) ≤ area T * area U := by
  unfold area
  rw [sum_mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_mul_sq_le_sq_mul_sq univ (T i) (U j)

theorem mass_distance {T U : A → C → ℝ} (h : area T ≤ 1) (g : area U ≤ 1) :
    area (fun i j => pair T T i j - pair U U i j) ≤ 4*area (fun i j => T i j-U i j) := by
  let X := fun i j => T i j - U i j
  have e (i j) : pair T T i j - pair U U i j = pair T X i j + pair X U i j := by
    simp only [X,pair,mul_sub,sub_mul,sum_sub_distrib]
    ring
  have d : area (fun i j => pair T T i j - pair U U i j) ≤
      2*area (pair T X) + 2*area (pair X U) := by
    simp only [area,energy,mul_sum,← sum_add_distrib,e]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      by linarith only [sq_nonneg (pair T X i j - pair X U i j)]
  have a := (pair_distance T X).trans (mul_le_of_le_one_left (ap _) h)
  have b := (pair_distance X U).trans (mul_le_of_le_one_right (ap _) g)
  change _ ≤ 4*area X
  linarith only [a,b,d]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
