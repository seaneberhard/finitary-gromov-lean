/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCosWeights

/-! Bounding a sum over positive and negative lags by two copies of one interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem lag_part (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (s : Finset ℕ)
    (a : ∀ k ∈ s, lagIndex n k < l)
    (b : Set.InjOn (lagIndex n) (s:Set ℕ)) :
    ∑ k ∈ s, f (lagIndex n k) ≤ ∑ k ∈ range l, f k := by
  rw [← sum_image b]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k h
    obtain ⟨i,w,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (a _ w)
  · exact fun k _ _ => p k

theorem lag_both (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (a : n < l) :
    ∑ k ∈ range l, f (lagIndex n k) ≤ 2*∑ k ∈ range l, f k := by
  rw [← sum_filter_add_sum_filter_not _ (fun k => k < n),two_mul]
  apply add_le_add <;> apply lag_part f p
  all_goals
    simp only [Set.InjOn,mem_coe,mem_filter,mem_range,lagIndex]
    omega

theorem lag_total (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (l : ℕ) :
    ∑ n ∈ range l, ∑ k ∈ range l, f (lagIndex n k) ≤
      (l:ℝ)*(2*∑ k ∈ range l, f k) := by
  exact (sum_le_sum fun _ h => lag_both f p (mem_range.mp h)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

end Front
end BGT.Gap.Power.Rotations
