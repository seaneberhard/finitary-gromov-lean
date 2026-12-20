/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairSeparation

/-! Selecting a few directions from the high spectrum suffices for the full square sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule ContinuousLinearMap InnerProductSpace

theorem few_expensive {L : Type} {a : L → ℝ} {u : Finset L} {w θ : ℝ} {k : ℕ}
    (pos : 0 < k) (scale : 1 ≤ (k:ℝ)^2*θ)
    (low : ∀ i ∉ u, a i ≤ θ)
    (pay : ∀ v ⊆ u, v.card ≤ k → ∑ i ∈ v, a i ≤ w) :
    ∃ v ⊆ u, v.card ≤ k ∧ ∀ i ∉ v, a i ≤ w^2+θ := by
  classical
  let v := u.filter fun i => w < (k:ℝ)*a i
  have kp : (0:ℝ) < k := by exact_mod_cast pos
  refine ⟨v,filter_subset _ _,?_,?_⟩
  · by_contra! h
    obtain ⟨s,sub,card⟩ := exists_subset_card_eq h.le
    have nn : s.Nonempty := card_pos.mp (card.symm ▸ pos)
    have bad : ∑ _i ∈ s, w < ∑ i ∈ s, (k:ℝ)*a i :=
      sum_lt_sum_of_nonempty nn (fun i hi => (mem_filter.mp (sub hi)).2)
    rw [sum_const,nsmul_eq_mul,card,← mul_sum] at bad
    exact bad.not_ge (mul_le_mul_of_nonneg_left (pay s (sub.trans (filter_subset _ _)) card.le) kp.le)
  intro i hi
  by_cases h : i ∈ u
  · have cut : (k:ℝ)*a i ≤ w := le_of_not_gt fun b => hi (mem_filter.mpr ⟨h,b⟩)
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos kp)
    nlinarith only [mul_le_mul_of_nonneg_left cut kp.le,scale,sq_nonneg ((k:ℝ)*w-1),
      mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg w)]
  exact (low i h).trans (le_add_of_nonneg_left (sq_nonneg _))

variable {E B L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype B] [Fintype L]
  {b : OrthonormalBasis L ℝ (E ⊗[ℝ] E)} {a : L → ℝ} {z : B → (E ⊗[ℝ] E)}
  {u : Finset L}

theorem selective_squares (d : Diagonal b (mat (raw z)) a) (nn : ∀ i, 0 ≤ a i)
    {θ w : ℝ} {k : ℕ} (pos : 0 < k) (scale : 1 ≤ (k:ℝ)^2*θ)
    (p : 0 ≤ θ) (tr : ∑ i, a i ≤ 1) (low : ∀ i ∉ u, a i ≤ θ)
    (pay : ∀ v ⊆ u, v.card ≤ k → ∑ i ∈ v, a i ≤ w) :
    ‖raw z‖^2 ≤ (2*w)^2 + θ := by
  obtain ⟨v,sub,card,small⟩ := few_expensive pos scale low pay
  refine (upper_squares d nn (by positivity) tr small (pay v sub card)).trans ?_
  nlinarith only [sq_nonneg w]

end Sketch
end BGT.Gap.Power.Rotations
