/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscTriangle
public import PowerGap.DiscAdvance

/-! A product of two one-variable polynomials has an exact square-grid expansion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem grid_pair (N : ℕ) (f g : ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => f i*g j) z = poly N f z * (z * poly N g z) := by
  unfold grid poly
  rw [mul_sum (range N) _ z,sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_succ,pow_add]
  ring

theorem grid_sub (N : ℕ) (f g : ℕ → ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => f i j - g i j) z = grid N f z - grid N g z := by
  simp only [grid,sub_mul,sum_sub_distrib]

theorem grid_add (N : ℕ) (f g : ℕ → ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => f i j + g i j) z = grid N f z + grid N g z := by
  simp only [grid,add_mul,sum_add_distrib]

theorem grid_scale (N : ℕ) (a : ℂ) (f : ℕ → ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => a * f i j) z = a * grid N f z := by
  simp only [grid,mul_assoc,mul_sum]

theorem grid_of_sum {ι : Type} [Fintype ι] (N : ℕ) (f : ι → ℕ → ℕ → ℂ) (z : ℂ) :
    grid N (fun i j => ∑ k, f k i j) z = ∑ k, grid N (f k) z := by
  simp only [grid,sum_mul]
  rw [sum_comm (s := (univ : Finset ι))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem grid_residual (N : ℕ) (A B : MomentGrid) (m : ℕ) (z : ℂ) :
    grid N (convolutionTerm A B m) z = residual N A B m z := by
  unfold convolutionTerm residual rowNext
  rw [grid_sub _ (fun i j => A 0 i*A m (j+1)) (fun i j => B 1 i*A (m+1) j),
      grid_pair N (A 0) (fun j => A m (j+1)),grid_pair N (B 1) (A (m+1))]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
