/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RootBands

/-! Bound the large prime factors and express the total loss in the working scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000 in
theorem large_factor {p : ℕ} (hp : 256^2 ≤ p) :
    rootFactor p ^ 2700 ≤ p := by
  have h := ratio_le (m := 256) (by decide) hp
  have l : 2 ≤ p := le_trans (by decide) hp
  refine (pow_le_pow_left₀ (rootFactor_pos l).le h 2700).trans ?_
  have pos : (0:ℝ) < ↑(256-1:ℕ) := by exact_mod_cast (by decide : 0 < 256-1)
  rw [bandRatio,div_pow,div_le_iff₀ (pow_pos pos _)]
  have u : (256:ℕ)^2700 ≤ 256^2*(256-1)^2700 := by decide
  exact_mod_cast u.trans (Nat.mul_le_mul_right _ hp)

set_option exponentiation.threshold 25000000

theorem large_product {q t : ℕ} (big : 6000001 ≤ t) (qp : 0 < q)
    (bound : q ≤ t^1524984) (s : Finset ℕ) (sub : s ⊆ q.primeFactors)
    (h : ∀ p ∈ s, 256^2 ≤ p) : ∏ p ∈ s, rootFactor p ≤ (t:ℝ)^884 := by
  apply le_of_pow_le_pow_left₀ (by decide : (2700:ℕ) ≠ 0) (by positivity)
  rw [← prod_pow,← pow_mul]
  have pos (p) (hp : p ∈ s) := rootFactor_pos (Nat.prime_of_mem_primeFactors (sub hp)).two_le
  refine (Finset.prod_le_prod₀ (fun p hp => pow_nonneg (pos p hp).le 2700)
    (fun p hp => large_factor (h p hp))).trans ?_
  have d : ∏ p ∈ s, p ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd q)
  rw [← Nat.cast_prod]
  exact_mod_cast (Nat.le_of_dvd qp d).trans (bound.trans
    (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1524984 ≤ 884*2700)))

theorem root_price {q t : ℕ} (big : 6000001 ≤ t) (qp : 0 < q)
    (bound : q ≤ t^1524984) :
    ∑ a ∈ q.divisors, (√(a:ℝ))⁻¹ ≤ (t:ℝ)^992 := by
  let s := q.primeFactors
  have a := below_256 (s := s.filter (· < 256^2))
    (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)
    (fun _ hp => (mem_filter.mp hp).2)
  have b := large_product big qp bound (s.filter (fun p => ¬ p < 256^2))
    (filter_subset _ _) (fun _ hp => le_of_not_gt (mem_filter.mp hp).2)
  have h : (2:ℝ)^(8*256) ≤ (t:ℝ)^108 := by
    have step : (2:ℕ)^(8*256) ≤ t^108 := by
      refine (Nat.pow_le_pow_right (by decide) (by decide : 8*256 ≤ 19*108)).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (le_trans (by decide : 2^19 ≤ 6000001) big) _
    exact_mod_cast step
  refine (root_factors qp).trans ?_
  rw [← prod_filter_mul_prod_filter_not q.primeFactors (· < 256^2),
    show 992 = 108+884 from rfl,pow_add]
  exact mul_le_mul (a.trans h) b (prod_nonneg (fun p hp =>
    (rootFactor_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le).le)) (by positivity)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
