/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscPhases

/-! Orthogonality on the phases takes squared norm of a polynomial to the energy of its coefficients. -/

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

def poly (n : ℕ) (f : ℕ → ℂ) (z : ℂ) := ∑ j ∈ range n, f j * z^j

theorem phase_monomial (hi : i < N) (hj : j < N) (a b : ℂ) :
    ∑ k ∈ range N, a*phase N k^i * conj (b*phase N k^j) =
      if i=j then (N:ℂ)*(a*conj b) else 0 := by
  have r (k : ℕ) : a*phase N k^i * conj (b*phase N k^j) =
      a*conj b*(phase N k^i * conj (phase N k^j)) := by rw [map_mul]; ring
  simp_rw [r]
  rw [← mul_sum,phase_sum hi hj]
  split <;> ring

theorem parseval (len : n ≤ N) (f : ℕ → ℂ) :
    ∑ k ∈ range N, ‖poly n f (phase N k)‖^2 = (N:ℝ)*∑ j ∈ range n, ‖f j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,← multiply_conj]
  simp only [poly,map_sum,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · simpa only [ite_true] using phase_monomial ((mem_range.mp hi).trans_le len)
      ((mem_range.mp hi).trans_le len) (f i) (f i)
  intro j hj h
  exact (phase_monomial ((mem_range.mp hi).trans_le len) ((mem_range.mp hj).trans_le len)
    (f i) (f j)).trans (ite_eq_right (Ne.symm h))

end Disc

end Sketch
end BGT.Gap.Power.Rotations
