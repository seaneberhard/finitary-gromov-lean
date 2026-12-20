/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscRadius
public import PowerGap.DiscReturnCost

/-! A prefix of order one half in logarithmic scale suffices for the nonexceptional trace conclusion at the full order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

set_option exponentiation.threshold 25000000
variable {t L M : ℕ}

def prefixDegree (m : ℕ) := m/2+14

theorem window_powers (big : 6000001 ≤ t) (low : 100 ≤ m) (high : m+8 ≤ t)
    (e : 0 ≤ ε) (l : power t (prefixDegree m)*ε ≤ 1) :
    Window (t^(m+6)) (t^m) (t^(prefixDegree m)) (t^2) ε := by
  have p : 0 < t := by omega
  have u : t^(m+6) ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  have q : prefixDegree m ≤ m := by unfold prefixDegree; omega
  have d : 0 < t^(prefixDegree m) := by positivity
  refine ⟨le_trans (by omega : 12 ≤ t) (Nat.le_self_pow (by omega) _),u,
    Nat.pow_le_pow_right p (by omega),Nat.pow_le_pow_right p q,
    pow_dvd_pow _ (by omega),d,return_limit d e l (return_room big (by unfold prefixDegree; omega)),?_⟩
  exact ⟨t^(m+3),Nat.pow_le_pow_right p (by omega),return_scale big high _ d⟩

theorem within_tol (big : 6000001 ≤ t) : (power t 2)⁻¹ ≤ tol := by
  rw [← one_div,tol]
  apply one_div_le_one_div_of_le (by norm_num)
  unfold power
  rw [Nat.cast_pow]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show (6000001:ℝ) ≤ t by exact_mod_cast big) 2)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
