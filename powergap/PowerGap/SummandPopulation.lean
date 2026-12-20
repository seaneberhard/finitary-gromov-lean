/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandParameters

/-! Selected dimension covers the required fraction and the translated phase cost fits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem Parameters.cover (s : Parameters t e i d a) :
    384*d < t^(e-1163850)*t^1164000 := by
  rw [← pow_add]
  have p := s.lo
  apply lt_of_lt_of_le _ (step s.big (by omega : e+1 < e-1163850+1164000)
    (by decide : 385 ≤ 6000001))
  have z := s.big
  exact (Nat.mul_le_mul_left _ s.high).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by omega) _))

theorem Parameters.population (s : Parameters t e i d a) :
    4*(160*t^a) + 8*t^(1163854-i)*t^(e-1163850) ≤ 3*d := by
  have z := s.start
  have p := s.lo
  have h := s.span
  rw [← mul_assoc,mul_assoc 8,← pow_add]
  have u := (step s.big (by omega : a < e) (by decide : 4*160 ≤ 6000001)).trans s.low
  have v := (step s.big (by omega : (1163854-i)+(e-1163850) < e)
    (by decide : 8 ≤ 6000001)).trans s.low
  omega

theorem Parameters.test (s : Parameters t e i d a) :
    4*((d:ℝ)*invPower t (i-3+3)) ≤ power t (1163854-i)*power t (e-1163850) := by
  rw [← mul_assoc,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos s.big _),power_mul,power_mul]
  have z := s.start
  have h := s.stop
  have p := s.lo
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.high) (by norm_num : (0:ℝ) ≤ 4)).trans
    (power_gain s.big (by omega) (by norm_num))

theorem Parameters.labels (s : Parameters t e i d a) :
    (t^1164270+3)*2 ≤ t^(e+1164000-i) ∧ 20*d+(t^1164270+3)*2 ≤ t^3000004 := by
  have z := s.big
  have y := s.stop
  have h := step z (by decide : 1164270 < 3000001) (by decide : 8 ≤ 6000001)
  have u : 0 < t^1164270 := pow_pos (by omega : 0 < t) _
  have v := s.hi
  have w := step z (by decide : 3000001 < 3000004) (by decide : 21 ≤ 6000001)
  have p := s.lo
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 3000001 ≤ e+1164000-i)
  omega

theorem Parameters.charge (s : Parameters t e i d a) :
    t^(e+1164000-i)+(t^1164270+3)*2 ≤ d*t^(1899499-(i+i+i)) := by
  have p := s.lo
  have z := s.stop
  have w := s.labels.1
  refine (show _ ≤ 2*t^(e+1164000-i) by omega).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ s.low)
  rw [← pow_add]
  exact step s.big (by omega) (by decide)

end Summand

end Sketch
end BGT.Gap.Power.Rotations
