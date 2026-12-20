/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscBilinear

/-! Splitting the sum of prefixes and its complementary sum into two half-scale sums and a Hankel rectangle. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

def down (m : ℕ) (f : ℕ → ℝ) (z : ℂ) := ∑ i ∈ range m, realPoly i f z
def up (m : ℕ) (f : ℕ → ℝ) (z : ℂ) := m * realPoly m f z - down m f z

theorem real_append (n m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    realPoly (n+m) f z =
      realPoly n f z + z^n * realPoly m (fun j => f (n+j)) z :=
  poly_append n m (fun j => (f j:ℂ)) z

theorem down_succ (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    down (m+1) f z = down m f z + realPoly m f z := sum_range_succ _ _

theorem up_succ (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    up (m+1) f z = up m f z + (m+1:ℂ) * (f m * z^m) := by
  rw [up,up,down_succ,Nat.cast_succ,realPoly,poly_succ,realPoly]
  ring

theorem rect_diff (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    hankelSq m f z = ∑ i ∈ range m, (realPoly (m+i) f z - realPoly i f z) := by
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm m i,real_append,add_sub_cancel_left,realPoly,poly,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

theorem down_double (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    down (m+m) f z = 2 * down m f z + hankelSq m f z := by
  rw [rect_diff,sum_sub_distrib,down,down,sum_range_add]
  ring

theorem up_double (m : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    up (m+m) f z = 2 * (z^m * up m (fun j => f (m+j)) z) + hankelSq m f z := by
  have q : hankelSq m f z = m * realPoly m f z +
      z^m * down m (fun j => f (m+j)) z - down m f z := by
    rw [rect_diff,sum_sub_distrib,down,down]
    simp only [real_append m,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  rw [up,up,down_double,real_append,Nat.cast_add,q]
  ring
end Disc

end Sketch
end BGT.Gap.Power.Rotations
