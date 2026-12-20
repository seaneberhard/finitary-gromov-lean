/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreSteps

/-! Charging the common square record and the phase choice in a trace cluster. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t e d j : ℕ}

theorem common_cost (e : ℕ) (big : 6000001 ≤ t) :
    (t^50+3)*2 + (t^40+3)*((160*t^((Rotations.splitAt e)+25))*(160*t^((Rotations.splitAt e)+25))) ≤ t^(2*(Rotations.splitAt e)+200) := by
  have tp : 0 < t := by omega
  have h (n : ℕ) : t^n+3 ≤ t^(n+1) := by
    rw [pow_succ']
    have g := Nat.mul_le_mul_right (t^n) (show 4 ≤ t by omega)
    have v := pow_pos tp n
    omega
  have u : 160*t^((Rotations.splitAt e)+25) ≤ t^(((Rotations.splitAt e)+25)+1) := by
    rw [pow_succ' t ((Rotations.splitAt e)+25)]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.add_le_add (Nat.mul_le_mul (h 50) (show 2 ≤ t^1 by simpa using (show 2 ≤ t by omega)))
    (Nat.mul_le_mul (h 40) (Nat.mul_le_mul u u))).trans ?_
  simp only [← pow_add]
  exact power_add (by omega) (by omega) (by omega)

theorem common_total (big : 6000001 ≤ t) (lo : t^e ≤ d) (room : (2*(Rotations.splitAt e)+200) ≤ e+(j+4)) :
    2^(d*t^(j+4))*2^((t^50+3)*2+(t^40+3)*((160*t^((Rotations.splitAt e)+25))*(160*t^((Rotations.splitAt e)+25)))) ≤
      2^(d*t^(j+5)) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := (common_cost e big).trans ((Nat.pow_le_pow_right (by omega : 0 < t) room).trans
    ((pow_add t e (j+4)).le.trans (Nat.mul_le_mul_right _ lo)))
  rw [show j+5 = j+4+1 by omega,pow_succ' t (j+4),mul_left_comm d t]
  exact (Nat.add_le_add le_rfl h).trans ((two_mul _).symm.le.trans
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)))

theorem core_lengths (big : 6000001 ≤ t) {a b : ℕ} (lt : 62 ≤ b) :
    coreM t * (1*(2*coreH t)) ≤ (a+1)*(2*(2^(t^b))) := by
  have h : coreM t * coreH t ≤ 2^(t^b) := by
    rw [coreM,coreH,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (power_add (by omega) (by omega) (by omega))
  rw [one_mul,mul_left_comm]
  exact (Nat.mul_le_mul_left 2 h).trans (Nat.le_mul_of_pos_left _ (by omega))

end Sketch
end BGT.Gap.Power.Rotations
