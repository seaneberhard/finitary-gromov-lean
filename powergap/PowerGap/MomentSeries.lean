/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ConjugateMoments

/-! A truncated convolution bound and the finite triangular moment recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε : ℝ}

def triangle (p q : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (k+1), p i * q (k-i)

theorem triangle_succ (p q : ℕ → ℝ) (k : ℕ) :
    triangle p q (k+1) = triangle (fun i => p (i+1)) q k + p 0*q (k+1) := by
  rw [triangle,sum_range_succ',triangle]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

theorem triangle_series (p q : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ range (K+1), triangle p q k =
      p 0 * (∑ i ∈ range (K+1), q i) +
      ∑ k ∈ range K, triangle (fun i => p (i+1)) q k := by
  rw [sum_range_succ',sum_range_succ' q]
  simp_rw [triangle_succ]
  rw [sum_add_distrib,← mul_sum]
  have e : triangle p q 0 = p 0 * q 0 := by simp [triangle]
  rw [e]
  ring

theorem triangle_bound (p q : ℕ → ℝ) (a : ∀ i, 0 ≤ p i) (b : ∀ i, 0 ≤ q i) (K : ℕ) :
    ∑ k ∈ range K, triangle p q k ≤ (∑ i ∈ range K, p i) * ∑ j ∈ range K, q j := by
  induction K generalizing p with
  | zero => simp
  | succ K ih =>
    rw [triangle_series,sum_range_succ' p,add_comm _ (p 0),add_mul]
    refine add_le_add le_rfl ((ih _ (fun _ => a _)).trans
      (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => a _)))
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) fun _ _ _ => b _

def sizeTail (A : MomentGrid) (m K : ℕ) := ∑ j ∈ range K, ‖A m (j+1)‖

def firstSum (A B : MomentGrid) (m k : ℕ) :=
  ∑ i ∈ range (k+1), B 1 i * A (m+1) (k-i)

def tailSum (A : MomentGrid) (m k : ℕ) :=
  ∑ i ∈ range k, A 0 (i+1) * A m (k-i)

theorem recursion_eq (h : A 0 0 = 1) (B : MomentGrid) (m k : ℕ) :
    A m (k+1) = loopDefect A B m k + firstSum A B m k - tailSum A m k := by
  rw [loopDefect,firstSum,tailSum]
  simp only [convolutionTerm,sum_sub_distrib,sub_add_cancel]
  rw [sum_range_succ',Nat.sub_zero,h,one_mul,eq_sub_iff_add_eq,add_comm (A m (k+1))]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show k-(i+1)+1 = k-i from by have := mem_range.mp hi; omega]

theorem first_sum_bound (A B : MomentGrid) (m K : ℕ) :
    ∑ k ∈ range (K+1), ‖firstSum A B m k‖ ≤
      (‖B 1 0‖ + sizeTail B 1 K) * (‖A (m+1) 0‖ + sizeTail A (m+1) K) := by
  have h (k : ℕ) :
      ‖firstSum A B m k‖ ≤ triangle (fun i => ‖B 1 i‖) (fun i => ‖A (m+1) i‖) k := by
    unfold firstSum
    exact (norm_sum_le _ _).trans_eq (by simp only [triangle,norm_mul])
  refine (sum_le_sum fun k _ => h k).trans ((triangle_bound _ _
    (fun i => norm_nonneg _) (fun i => norm_nonneg _) _).trans_eq ?_)
  unfold sizeTail
  rw [sum_range_succ',sum_range_succ' (fun i => ‖A (m+1) i‖)]
  ring

theorem tail_sum_bound (A : MomentGrid) (m K : ℕ) :
    ∑ k ∈ range (K+1), ‖tailSum A m k‖ ≤ sizeTail A 0 K * sizeTail A m K := by
  have h (k : ℕ) :
      ‖tailSum A m (k+1)‖ ≤ triangle (fun i => ‖A 0 (i+1)‖) (fun i => ‖A m (i+1)‖) k := by
    unfold tailSum
    refine (norm_sum_le _ _).trans_eq ?_
    apply sum_congr rfl
    intro i e
    dsimp
    rw [norm_mul,show k+1-i=k-i+1 from by have := mem_range.mp e; omega]
  rw [sum_range_succ',show tailSum A m 0 = 0 from by simp [tailSum],norm_zero,add_zero]
  exact (sum_le_sum fun i _ => h i).trans (triangle_bound _ _
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) K)

theorem Meets.triangular (p : Meets L ε A B) (a : A 0 0 = 1) (i : m ≤ L) (r : k+1 ≤ L) :
    sizeTail A m (k+1) ≤ ε*2^m + (‖B 1 0‖ + sizeTail B 1 k) *
      (‖A (m+1) 0‖ + sizeTail A (m+1) k) + sizeTail A 0 k * sizeTail A m k := by
  have e : ∑ n ∈ range (k+1), ‖loopDefect A B m n‖ ≤ ε*2^m :=
    (sum_le_sum_of_subset_of_nonneg (range_mono r) (fun _ _ _ => norm_nonneg _)).trans (p m i)
  have h n : ‖A m (n+1)‖ ≤ ‖loopDefect A B m n‖ + ‖firstSum A B m n‖ + ‖tailSum A m n‖ := by
    rw [recursion_eq a B]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (sum_le_sum fun n _ => h n).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add e (first_sum_bound _ _ _ _)) (tail_sum_bound _ _ _)

end Sketch
end BGT.Gap.Power.Rotations
