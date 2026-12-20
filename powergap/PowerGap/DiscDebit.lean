/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscCharge

/-! The basic tolerance and the difference of two Fourier sums. -/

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

def tol : ℝ := 1/100000000

theorem tol_pos : 0 < tol := by norm_num [tol]

theorem realPoly_sub (N : ℕ) (f g : ℕ → ℝ) (z : ℂ) :
    realPoly N (fun i => f i-g i) z = realPoly N f z - realPoly N g z := by
  simp only [realPoly,poly,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
