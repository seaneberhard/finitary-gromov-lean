/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhMassFinal

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! A bound on the cumulative mass from the second moment at every threshold. -/

section
open Sketch

variable {ι : Type} {s : Finset ι} {l : ι → ℝ} {z t : ℝ}

theorem cumulative_tail (zp : 0 ≤ z) (tp : 0 ≤ t)
    (pos : ∀ i ∈ s, 0 < l i) (cap : ∀ i ∈ s, l i ≤ t)
    (part : ∀ (r : Finset ι), r ⊆ s → ∀ a : ℝ, 0 < a →
      (∀ i ∈ r, l i ≤ a) → ∑ i ∈ r, (l i)^2 ≤ z*a^2) :
    ∑ i ∈ s, l i ≤ 4*z*t := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · rw [e,sum_empty]; positivity
    obtain ⟨j,hj,h⟩ := s.exists_max_image l ne
    have jp := pos j hj
    let r := s.filter fun i => l i ≤ l j/2
    have small : r ⊂ s := by
      refine ⟨filter_subset _ _,fun hs => ?_⟩
      have a := (mem_filter.mp (hs hj)).2
      linarith
    have low := ih r small (by positivity : 0 ≤ l j/2)
      (fun i hi => pos i (small.1 hi)) (fun _ h => (mem_filter.mp h).2)
      (fun _ g => part _ (Subset.trans g small.1))
    have high : ∑ i ∈ s \ r, l i ≤ 2*z*l j := by
      apply le_of_mul_le_mul_left _ jp
      rw [mul_sum]
      have q := part (s \ r) sdiff_subset _ jp (fun i hi => h i (sdiff_subset hi))
      refine le_trans ?_ (show 2*(∑ i ∈ s \ r, l i^2) ≤ l j*(2*z*l j) by linarith)
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have p := sdiff_subset hi
      have v : l j/2 ≤ l i := le_of_not_ge fun g => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨p,g⟩)
      nlinarith only [mul_le_mul_of_nonneg_right v (pos i p).le]
    rw [← sum_sdiff small.1]
    linarith only [low,high,mul_le_mul_of_nonneg_left (cap j hj) zp]

theorem tail_min (zp : 0 ≤ z)
    (pos : ∀ i ∈ s, 0 < l i) (en : ∑ i ∈ s, l i ≤ 1)
    (part : ∀ (r : Finset ι), r ⊆ s → ∀ a : ℝ, 0 < a →
      (∀ i ∈ r, l i ≤ a) → ∑ i ∈ r, (l i)^2 ≤ z*a^2) :
    ∑ i ∈ s, ∑ j ∈ s, min (l i) (l j) ≤ 8*z := by
  classical
  let w (i j : ι) := if l j ≤ l i then l j else 0
  have f : ∑ i ∈ s, ∑ j ∈ s, w i j ≤ 4*z := by
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 4*z) en)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    simp only [w,← sum_filter]
    exact cumulative_tail zp (pos i hi).le (fun _ h => pos _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2) (fun _ h => part _ (Subset.trans h (filter_subset _ _)))
  refine le_trans (b:=∑ i ∈ s, ∑ j ∈ s, (w i j+w j i)) ?_ ?_
  · refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    dsimp [w]
    split_ifs <;> have a := min_le_left (l i) (l j) <;> have b := min_le_right (l i) (l j) <;>
      linarith [pos i hi,pos j hj]
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j => w j i)]
  linarith

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
