/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscSignal
public import PowerGap.NormalizedFrame

/-! On each short block the Gram sum of the normalized operators is bounded by twice the number of shifts. -/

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

def Tiny (L : ℕ) (V : Rot E) := ∑ i ∈ range L, |coeff V i| ≤ 1/100

def corr (V : Rot E) (j i : ℕ) := tau (op ((V^j)⁻¹*V^i))

open TensorProduct

theorem corr_flip (V : Rot E) (i j : ℕ) : corr V i j = corr V j i := by
  rw [corr,corr,← frame_pair,← frame_pair]
  exact real_inner_comm (frame (op (V^j))) (frame (op (V^i)))

omit [FiniteDimensional ℝ E] in
theorem corr_move (V : Rot E) (n i j : ℕ) : corr V (n+i) (n+j) = corr V i j := by
  rw [corr,corr,pow_add,pow_add,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

omit [FiniteDimensional ℝ E] in
theorem corr_upper (V : Rot E) (u : i < j) : corr V i j = coeff V (j-1-i) := by
  rw [corr,coeff,show (V^i)⁻¹*V^j = V^(j-1-i+1) by
    rw [inv_mul_eq_iff_eq_mul,← pow_add,show i+(j-1-i+1)=j by omega]]

omit [FiniteDimensional ℝ E] in
theorem Tiny.col (t : Tiny L V) (l : n ≤ L) :
    ∑ i ∈ range n, |corr V i n| ≤ 1/100 := by
  have h := (sum_le_sum_of_subset_of_nonneg (range_mono l)
    (fun _ _ _ => abs_nonneg _)).trans (show ∑ i ∈ range L, |coeff V i| ≤ _ from t)
  rw [← sum_range_reflect (fun j => |coeff V j|) n] at h
  exact (sum_congr rfl fun i hi => congrArg abs (corr_upper V (mem_range.mp hi))).le.trans h

theorem Tiny.gram [Nontrivial E] (t : Tiny L V) (l : n ≤ L) :
    ∑ i ∈ range n, ∑ j ∈ range n, |corr V i j| ≤ 2*(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := t.col (by omega : n ≤ L)
    have b : ∑ j ∈ range n, |corr V n j| ≤ 1/100 :=
      (sum_congr rfl fun j _ => congrArg abs (corr_flip V n j)).le.trans a
    have h : |corr V n n| = 1 := by rw [corr,inv_mul_cancel,map_one,tau_one,abs_one]
    rw [sum_range_succ,sum_range_succ,h]
    simp only [sum_range_succ (fun j => |corr V _ j|) n,sum_add_distrib,Nat.cast_succ]
    linarith only [a,b,ih (by omega)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
