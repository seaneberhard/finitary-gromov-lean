/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Fractional

/-! With a sufficiently large fixed starting scale the dimension can be rounded up within a factor of two. This keeps the entire exponent of the discrete rotation estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

namespace Fractional

open Rotations
variable {D E H T N n k t i : ℕ}

theorem round (dp : 0 < D) (big : 2*D+1 ≤ T) (high : T^D ≤ n) :
    ∃ t : ℕ, T ≤ t ∧ n ≤ t^D ∧ t^D ≤ 2*n := by
  have ex : ∃ a : ℕ, n ≤ a^D := ⟨n,Nat.le_self_pow dp.ne' n⟩
  let t := Nat.find ex
  have first : n ≤ t^D := Nat.find_spec ex
  have nt : T ≤ t := by
    by_contra! e
    exact (Nat.pow_lt_pow_left e dp.ne').not_ge (high.trans first)
  have prior : (t-1)^D < n := lt_of_not_ge fun le =>
    (by have h : t ≤ t-1 := Nat.find_min' ex le
        omega)
  have b := binomial_block (q := t-1) (d := D) (by omega) (by omega)
  rw [show t-1+1 = t by omega] at b
  exact ⟨t,nt,first,b.trans (Nat.mul_le_mul_left _ prior.le)⟩

theorem saved (ep : 0 < E) (le : E ≤ D) (np : 0 < N)
    (up : t^D ≤ 2*(N*k)) (cost : k^E ≤ ((10000:ℕ)^i)^D) :
    t^E ≤ 2*N*10000^i := by
  by_contra! bad
  apply (Nat.pow_lt_pow_left bad (by omega : D ≠ 0)).not_ge
  rw [← pow_mul,mul_comm E D,pow_mul,mul_pow]
  rw [← mul_assoc] at up
  refine (Nat.pow_le_pow_left up _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) le) cost

theorem tight (ep : 0 < E) (le : E ≤ D) (length : H ≤ E)
    (big : 2*D+1 ≤ T) (start : T^D ≤ N) (np : 0 < N)
    (packing : ∀ t, T ≤ t → RotationPacking (2^(t^H)) (t^D) (2^(t^(D+E))))
    (kp : 0 < k) (cost : k^E ≤ ((10000:ℕ)^i)^D) :
    RotationPacking (baseAt (4*N^2) i) (N*k) (baseAt (4*N^2) i ^ k) := by
  obtain ⟨t,ht,d,up⟩ := round (D := D) (T := T) (by omega) big
    (start.trans (Nat.le_mul_of_pos_right _ kp))
  have early := saved ep le np up cost
  unfold baseAt
  rw [← pow_mul]
  apply packing_mono (packing t ht) (by positivity) _ d
  · apply Nat.pow_le_pow_right (by decide)
    rw [pow_add]
    refine (Nat.mul_le_mul up early).trans_eq ?_
    unfold level
    ring
  · apply Nat.pow_le_pow_right (by decide)
    refine ((Nat.pow_le_pow_right (by omega : 0 < t) length).trans early).trans ?_
    unfold level
    apply Nat.mul_le_mul_right
    have a : N ≤ N^2 := Nat.le_self_pow (by decide) _
    omega

end Fractional

end BGT.Gap.Power
