/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationMean

/-! A large fibre of a finite map retains essentially the mean of a bounded score. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I J : Type} [DecidableEq J] {s : Finset I} {c : Finset J} {f : I → ℝ}
  {N G K : ℕ} {u : ℝ}

theorem small_fibre_bound (p : 0 ≤ u) (k : 0 < K)
    (bound : s.Nonempty → (𝔼 i ∈ s, f i) ≤ 10)
    (low : s.Nonempty → N ≤ K*s.card → (𝔼 i ∈ s, f i) ≤ u) :
    (∑ i ∈ s, f i) ≤ s.card*u + 10*N/K := by
  rw [← card_mul_expect]
  rcases s.eq_empty_or_nonempty with h|h
  · simp only [h,card_empty,Nat.cast_zero,zero_mul,zero_add]
    positivity
  by_cases t : N ≤ K*s.card
  · exact (mul_le_mul_of_nonneg_left (low h t) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_left (bound h) (by positivity)).trans
    (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [le_div_iff₀ (by exact_mod_cast k)]
  have x : (K:ℝ)*s.card ≤ N := by exact_mod_cast (not_le.mp t).le
  linarith only [x]

theorem heavy_fibre {g : I → J} (h : s.Nonempty) (into : ∀ x ∈ s, g x ∈ c)
    (k : 0 < K) (budget : c.card^2 ≤ G*s.card) (p : 0 ≤ u)
    (bound : ∀ y ∈ c, (s.filter (fun i => g i = y)).Nonempty →
      (𝔼 i ∈ s with g i = y, f i) ≤ 10)
    (hi : u+10*G/K < 𝔼 i ∈ s, f i) :
    ∃ y ∈ c, (s.filter (fun i => g i = y)).Nonempty ∧
      c.card ≤ K*(s.filter (fun i => g i = y)).card ∧
      u < 𝔼 i ∈ s with g i = y, f i := by
  by_contra! z
  have w := sum_le_sum (s := c) fun j hj => small_fibre_bound p k (bound j hj) (z j hj)
  rw [sum_fiberwise_of_maps_to into,sum_add_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul,
    ← Nat.cast_sum,card_eq_sum_card_fiberwise into |>.symm,← card_mul_expect] at w
  have b : (c.card:ℝ)^2 ≤ G*s.card := by exact_mod_cast budget
  have r : (c.card:ℝ)*(10*c.card/K) ≤ s.card*(10*G/K) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [b]) (by positivity)
  apply (not_lt_of_ge _ hi)
  exact le_of_mul_le_mul_left (w.trans (by rw [mul_add]; gcongr))
    (by exact_mod_cast h.card_pos : 0 < (s.card:ℝ))

end Sketch
end BGT.Gap.Power.Rotations
