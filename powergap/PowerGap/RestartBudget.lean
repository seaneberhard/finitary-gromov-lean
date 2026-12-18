/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrbitRestart

/-! The first ascent pays for the graph argument as well. The second ascent starts again from its own net, so the bit costs from the two runs do not multiply. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 600001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem orbit_budget (big : 600001 ≤ t) {d w : ℕ} (base : t^268748 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*800 ≤ 47066*799) :
    charges t (2*(d*t^221667)) n+20*d ≤ d*t^268738 := by
  have p : 0 < t := by omega
  have dp : 0 < d := lt_of_lt_of_le (pow_pos p _) base
  have k : 2*(d*t^221667)+t^4 ≤ d*t^221668 := by
    have y := (Nat.pow_le_pow_right p (by decide : 4 ≤ 221667)).trans
      (Nat.le_mul_of_pos_left _ dp)
    rw [pow_succ' t 221667,mul_left_comm d t]
    exact le_trans (by omega : 2*(d*t^221667)+t^4 ≤ 3*(d*t^221667))
      (Nat.mul_le_mul_right _ (by omega))
  have m := (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans (rounds_length big fit)
  have c : charges t (2*(d*t^221667)) n ≤ d*t^(47066+221668) := by
    refine (Nat.le_add_right _ (t^4)).trans ?_
    rw [charges_id]
    refine (Nat.mul_le_mul m k).trans ?_
    rw [mul_left_comm,← pow_add]
  have e : 20*d ≤ d*t^1 := by rw [pow_one,mul_comm 20]; exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.add_le_add c e).trans ((Nat.left_distrib d _ _).symm.le.trans
    (Nat.mul_le_mul_left _ (power_add (by omega) (by decide) (by decide))))

theorem restart_cost (big : 600001 ≤ t) {d w : ℕ} (base : t^268748 ≤ d)
    (small : n ≤ rounds t w) (fit : (w+42)*800 ≤ 47066*799) :
    charges t (2*(d*t^221667)) n+1 ≤ d*t^268738 := by
  have p : 0 < d := (pow_pos (by omega : 0 < t) _).trans_le base
  exact (Nat.add_le_add_left (by omega : 1 ≤ 20*d) _).trans (orbit_budget big base small fit)

end Sketch
end BGT.Gap.Power.Rotations
