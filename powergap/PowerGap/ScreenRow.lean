/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScreenTerm

/-! Sum the other factors in the convolution before adding up the rank errors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε δ : ℝ}

theorem small_tail_one (a : ∀ m i, ‖A m i‖ ≤ 1) (m : ℕ) (h : k ≤ 1) :
    sizeTail A m k ≤ 2^m := by
  refine le_trans ?_ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  interval_cases k
  · simp [sizeTail]
  simpa [sizeTail] using a m 1

theorem small_rows (a : ∀ m i, ‖A m i‖ ≤ 1) (b : ∀ m i, ‖B m i‖ ≤ 1)
    (m : ℕ) (h : k ≤ 1) : TightRows A B m k :=
  ⟨by simpa using small_tail_one a 0 h,by simpa using small_tail_one b 1 h,
   small_tail_one a m h,small_tail_one a (m+1) h⟩

theorem head_tail (a : ∀ m i, ‖A m i‖ ≤ 1) (m : ℕ) (h : n ≤ k) :
    ∑ j ∈ range (n+1), ‖A m j‖ ≤ sizeTail A m k + 1 := by
  rw [sum_range_succ']
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => norm_nonneg _)) (a _ _)

theorem screen_row (a : ∀ m i, ‖A m i‖ ≤ 1) (b : ∀ m i, ‖B m i‖ ≤ 1)
    (row : TightRows A B m k) (h : n ≤ k) (fee : (↑(n+1:ℕ):ℝ)*ε ≤ 1) :
    ∑ i ∈ range (n+1), loopPrice A B ε m i (n-i) ≤ 12*2^m := by
  have u := sum_range_reflect (fun i => ‖A m (i+1)‖) (n+1)
  have v := sum_range_reflect (fun i => ‖A (m+1) i‖) (n+1)
  rw [Nat.add_sub_cancel] at u v
  have w : ∑ i ∈ range (n+1), ‖A m (i+1)‖ ≤ sizeTail A m k + 1 := by
    rw [sum_range_succ]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun _ _ _ => norm_nonneg _)) (a _ _)
  simp only [loopPrice,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [u,v]
  obtain ⟨e,f,g,k'⟩ := row
  rw [pow_succ] at k'
  linarith only [w,head_tail a 0 h,head_tail b 1 h,head_tail a (m+1) h,e,f,g,k',fee,
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

end Sketch
end BGT.Gap.Power.Rotations
