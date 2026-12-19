/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscComplex
public import PowerGap.DiscFactors

/-! The scalar coordinate inequalities apply to each real linear combination of the consecutive words. -/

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

variable {F : ℕ → E →L[ℝ] E}

theorem ctau_row (J : E →L[ℝ] E) (F : ℕ → E →L[ℝ] E) (c : ℕ → ℝ) (N : ℕ) :
    ctau J (∑ i ∈ range N, c i • F i) = ∑ i ∈ range N, (c i:ℂ) * ctau J (F i) := by
  apply Complex.ext <;> simp [ctau,mul_sum,Complex.re_sum,Complex.im_sum]

omit [FiniteDimensional ℝ E] in
theorem commute_row (v : ∀ i, Commute J (F i)) (c : ℕ → ℝ) (N : ℕ) :
    Commute J (∑ i ∈ range N, c i • F i) := by
  show _ * _ = _ * _
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,(v i).eq]

theorem left_dominate (s : ScalarList J K) (v : ∀ i, Commute J (F i)) (l : Fin 4) :
    dominated (leftTest (units4 J K l) F) (fun i => ctau J (F i)) := by
  intro c n
  have a := unit_entry s (commute_row v c n) l
  rw [ctau_row] at a
  simpa only [leftTest,mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul] using a

theorem right_dominate (s : ScalarList J K) (b : Commute J B) (v : ∀ i, Commute J (F i))
    {w : Fin 4} (lo : w = 0 ∨ w = 1) (l : Fin 4) :
    dominated (rightTest (units4 J K l) (units4 J K w) B F) (fun i => ctau J (B*F i)) := by
  intro c n
  have a := mixed_entry s b (commute_row v c n) lo l
  simpa only [rightTest,mul_sum,mul_smul_comm,ctau_row,map_sum,map_smul,smul_eq_mul] using a

end Disc

end Sketch
end BGT.Gap.Power.Rotations
