/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RootFactors

/-! A factor estimate and the cost of one interval of primes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {p m : ℕ} {s : Finset ℕ}

theorem root_factor_le {a : ℝ} (_hp : 2 ≤ p) (g : 1 < a) (le : a^2 ≤ p) :
    rootFactor p ≤ a/(a-1) := by
  have pos : 0 < a := by linarith only [g]
  have u := (Real.le_sqrt pos.le (Nat.cast_nonneg _)).mpr le
  have z := inv_anti₀ pos u
  have id : a/(a-1) = (1-a⁻¹)⁻¹ := by
    rw [show 1-a⁻¹ = (a-1)/a by field_simp]
    field_simp
  rw [id]
  have n : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ g)
  exact inv_anti₀ n (sub_le_sub_left z _)

def bandRatio (m : ℕ) : ℝ := (m:ℝ)/(↑(m-1:ℕ):ℝ)

theorem ratio_small (g : 2 ≤ m) (test : m^m ≤ 4*(m-1)^m) :
    bandRatio m ^ m ≤ 4 := by
  have pos : (0:ℝ) < ↑(m-1:ℕ) := by exact_mod_cast (by omega : 0 < m-1)
  rw [bandRatio,div_pow,div_le_iff₀ (pow_pos pos _)]
  exact_mod_cast test

theorem ratio_one (g : 2 ≤ m) : 1 ≤ bandRatio m := by
  have pos : (0:ℝ) < ↑(m-1:ℕ) := by exact_mod_cast (by omega : 0 < m-1)
  rw [bandRatio,le_div_iff₀ pos,one_mul]
  exact_mod_cast Nat.sub_le m 1

theorem ratio_le (g : 2 ≤ m) (le : m^2 ≤ p) :
    rootFactor p ≤ bandRatio m := by
  have h : 2 ≤ p := (le_trans (by decide : 2 ≤ (2:ℕ)^2) (Nat.pow_le_pow_left g _)).trans le
  unfold bandRatio
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  exact root_factor_le h (by exact_mod_cast (by omega : 1 < m)) (by exact_mod_cast le)

theorem root_bound {c : ℝ} (g : 1 ≤ c)
    (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < m)
    (bound : ∀ p ∈ s, rootFactor p ≤ c) :
    ∏ p ∈ s, rootFactor p ≤ c ^ m := by
  have sub : s ⊆ range m := fun p hp => mem_range.mpr (l p hp)
  have card := card_le_card sub
  rw [card_range] at card
  refine (Finset.prod_le_prod₀ (fun p hp => (rootFactor_pos (h p hp)).le) bound).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ g card

theorem root_band (g : 2 ≤ m) (test : m^m ≤ 4*(m-1)^m)
    (h : ∀ p ∈ s, m^2 ≤ p) (l : ∀ p ∈ s, p < (2*m)^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*m) := by
  have r : ∀ p ∈ s, 2 ≤ p := fun p hp =>
    (le_trans (by decide : 2 ≤ (2:ℕ)^2) (Nat.pow_le_pow_left g _)).trans (h p hp)
  have b := root_bound (ratio_one g) r l (fun p hp => ratio_le g (h p hp))
  refine b.trans ?_
  rw [show (2*m)^2 = m*(4*m) by ring,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (ratio_one g)) _) (ratio_small g test) (4*m)).trans ?_
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← mul_assoc]
  exact le_rfl

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
