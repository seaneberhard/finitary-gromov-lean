/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RootBand

/-! The product over small primes is at most two to the power 2048. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {m : ℕ} {s : Finset ℕ}

theorem initial_band (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 4^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*4) := by
  have each (p) (hp : p ∈ s) : rootFactor p ≤ 4 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast h p hp
    exact (root_factor_le (a := 4/3) (h p hp) (by norm_num)
      (by linarith only [this])).trans (by norm_num)
  refine (root_bound (by norm_num : (1:ℝ) ≤ 4) h l each).trans ?_
  norm_num

theorem next_band (g : 2 ≤ m) (test : m^m ≤ 4*(m-1)^m)
    (prev : ∀ r : Finset ℕ, (∀ p ∈ r, 2 ≤ p) → (∀ p ∈ r, p < m^2) →
      ∏ p ∈ r, rootFactor p ≤ (2:ℝ) ^ (8*m))
    (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < (2*m)^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*(2*m)) := by
  let a := s.filter (· < m^2)
  let b := s.filter (fun p => ¬ p < m^2)
  have u := prev a (fun p hp => h p (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2)
  have z := root_band (s := b) g test
    (fun _ hp => le_of_not_gt (mem_filter.mp hp).2)
    (fun p hp => l p (mem_filter.mp hp).1)
  rw [← prod_filter_mul_prod_filter_not s (· < m^2), show 8*(2*m) = 8*m+8*m by omega,
    pow_add]
  exact mul_le_mul u z
    (prod_nonneg (fun p hp => (rootFactor_pos (h p (mem_filter.mp hp).1)).le)) (by positivity)

theorem below_8 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 8^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*8) :=
  next_band (m := 4) (by decide) (by decide)
    (fun _ => initial_band) h l

theorem below_16 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 16^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*16) :=
  next_band (m := 8) (by decide) (by decide)
    (fun _ => below_8) h l

theorem below_32 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 32^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*32) :=
  next_band (m := 16) (by decide) (by decide)
    (fun _ => below_16) h l

theorem below_64 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 64^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*64) :=
  next_band (m := 32) (by decide) (by decide)
    (fun _ => below_32) h l

theorem below_128 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 128^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*128) :=
  next_band (m := 64) (by decide) (by decide)
    (fun _ => below_64) h l

theorem below_256 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 256^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*256) :=
  next_band (m := 128) (by decide) (by decide)
    (fun _ => below_128) h l

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
