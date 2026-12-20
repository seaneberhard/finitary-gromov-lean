/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Horizon
public import PowerGap.Rotations
public import PowerGap.Exchange

/-! A concrete target for a gain in the growth exponent. The bound on the cover and the separation of its centers are uniform in the initial level. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Rotations

set_option exponentiation.threshold 25000000

/-- A sufficient rotation estimate. This definition makes no claim that it
holds. The horizon is 2^m, the precision is its inverse hundredth power,
and the desired logarithmic cost is n^(2 - 1/60000), in base two. -/
def RotationSaving : Prop :=
  ∃ N : ℕ, ∀ n m h : ℕ, N ≤ n → n^24 ≤ m^25 → n^119999 ≤ h^60000 →
    RotationPacking (2^m) n (2^h)

theorem RotationSaving.levels (h : RotationSaving) :
    ∃ M : ℕ, 100 ≤ M ∧ Sequence M 10001 := by
  obtain ⟨N₀,pack⟩ := h
  let N := N₀ + 100000
  have nn : 100000 ≤ N := by unfold N; omega
  have np : 0 < N := by omega
  have high : 100 ≤ N^2 := (by omega : 100 ≤ N).trans (Nat.le_self_pow (by decide) _)
  refine ⟨N^2,high,?_⟩
  intro i
  induction i with
  | zero =>
    rw [pow_zero]
    exact unit_criterion (by unfold baseAt; positivity)
  | succ i ih =>
    have le : baseAt (N^2) i ≤ baseAt (N^2) (i+1) := by
      unfold baseAt
      rw [level_step]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have ip : 0 < (10001:ℕ)^i := by positivity
    have dim : 4*(2*10001^(i+1)+4) ≤ N*10001^i := by
      rw [pow_succ]
      exact le_trans (by omega : 4*(2*(10001^i*10001)+4) ≤ 100000*10001^i)
        (Nat.mul_le_mul_right _ nn)
    have sc := scale_power high (K := 10001) (by decide) (by decide) i
    intro G _ _ S s vol
    refine sc.induction_step le (sc.from_rotations (p := baseAt (N^2) i) (by unfold baseAt; positivity) le
      (le_of_eq (by ring)) dim ?_) ih S s vol
    unfold baseAt
    rw [← pow_mul]
    refine pack _ _ _ ?_ ?_ ?_
    · exact (by unfold N; omega : N₀ ≤ N).trans (Nat.le_mul_of_pos_right _ ip)
    · exact horizon_price (a := 24) i np
        (comparison (d := 25) (j := 1) (by decide) (by decide) (by decide) (by decide))
    · exact target_price (a := 59999) i np
        (comparison (d := 5000) (j := 12) (by decide) (by decide) (by decide) (by decide))

end BGT.Gap.Power
