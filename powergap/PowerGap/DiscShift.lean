/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscGram

/-! Shift the long row for each short index. Its low-end correction uses only the short trace bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

def place (V : Rot E) (z : ℂ) (i j : ℕ) := (conj z)^i * (z^j*corr V i j)

omit [FiniteDimensional ℝ E] in
theorem place_norm (V : Rot E) (z : ℂ) (i j : ℕ) :
    ‖place V z i j‖ = ‖z‖^i * (‖z‖^j*|corr V i j|) := by
  rw [place,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]

omit [FiniteDimensional ℝ E] in
theorem place_forward (V : Rot E) (z : ℂ) (i j : ℕ) :
    place V z i (i+1+j) = (↑((‖z‖^2)^i):ℂ) * (z*((coeff V j:ℂ)*z^j)) := by
  have h : corr V i (i+1+j) = coeff V j := by
    rw [corr_upper V (by omega),show i+1+j-1-i=j by omega]
  rw [place,h,Complex.ofReal_pow,← multiply_conj,pow_add,pow_succ,mul_pow]
  ring

omit [FiniteDimensional ℝ E] in
theorem shifted (V : Rot E) (N i : ℕ) (z : ℂ) :
    ∑ j ∈ range N, place V z i (i+1+j) = (↑((‖z‖^2)^i):ℂ)*signal N V z := by
  simp only [place_forward,signal,realPoly,poly,mul_sum]

theorem Tiny.low [Nontrivial E] (t : Tiny L V) (u : ‖z‖ ≤ 1) (l : i ≤ L) :
    ‖∑ j ∈ range (i+1), place V z i j‖ ≤ 2 := by
  have d : |corr V i i| = 1 := by rw [corr,inv_mul_cancel,map_one,tau_one,abs_one]
  refine (norm_sum_le _ _).trans ?_
  have p (j : ℕ) : ‖place V z i j‖ ≤ |corr V j i| := by
    rw [place_norm,corr_flip]
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) u)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) u))
  refine (sum_le_sum fun j _ => p j).trans ?_
  rw [sum_range_succ,d]
  linarith only [t.col l]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
