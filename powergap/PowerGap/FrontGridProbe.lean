/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridLogs

/-! A dyadic degree and an explicit number of probes, with a small total loss. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


def probeBits (l : ℕ) := 10^110*l^2

theorem probe_degree (s : ProbeSpace t)
    (dim : d ≤ t^58260000) :
    ∃ e, d^2 ≤ 2^(2^e) ∧ (2*probeBits (2^e))^(2*10^49) ≤ t := by
  let q := Nat.log 2 t
  have h : 10^160 ≤ q := s.1
  have qp : q ≠ 0 := by omega
  let e := Nat.log 2 q+30
  have ell : (q+1)*116520000 ≤ 2^e := by
    have a : q+1 ≤ 2^(Nat.log 2 q+1) := Nat.lt_pow_succ_log_self (by decide) q
    rw [show e = Nat.log 2 q+1+29 from rfl,pow_add _ _ 29]
    exact Nat.mul_le_mul a (by decide)
  have up : 2^e ≤ q*2^30 := by
    rw [show e = Nat.log 2 q+30 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 qp)
  refine ⟨e,?_,?_⟩
  · have u := dim.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self
      (by decide : 1<2) t).le _)
    refine (Nat.pow_le_pow_left u 2).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ell
  apply le_trans _ s.2
  change _ ≤ q^(3*(2*10^49))
  rw [pow_mul q]
  apply Nat.pow_le_pow_left
  unfold probeBits
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up 2))).trans ?_
  rw [mul_pow]
  nlinarith only [Nat.mul_le_mul_left (q^2) h]

end Front
end BGT.Gap.Power.Rotations
