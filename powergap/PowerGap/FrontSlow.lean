/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRangeVolume

/-! An interval with a small relative increase of the packing price. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem slow_double (H : ℕ → ℕ) (pk : 0 < k) (s : ℕ)
    (step : ∀ i < k, (k+1)*H (s+i) ≤ k*H (s+i+1)) :
    2*H s ≤ H (s+k) := by
  have h (i : ℕ) (l : i ≤ k) :
      k*H s+i*H s ≤ k*H (s+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := ih (by omega)
      have b : H s ≤ H (s+i) :=
        Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans a) pk
      rw [Nat.succ_mul,Nat.add_succ]
      refine le_trans ?_ (step i l)
      rw [Nat.succ_mul,← add_assoc]
      exact Nat.add_le_add a b
  apply Nat.le_of_mul_le_mul_left _ pk
  rw [← mul_assoc,mul_comm k, mul_assoc,two_mul]
  exact h k le_rfl

theorem slow_interval (H : ℕ → ℕ) (pk : 0 < k) (p : 0 < H 0)
    (ceiling : H (m*k) < 2^m) :
    ∃ i < m*k, k*H (i+1) ≤ (k+1)*H i := by
  by_contra! loss
  have h (j : ℕ) (l : j ≤ m) : 2^j ≤ H (j*k) := by
    induction j with
    | zero => simpa using (show 1 ≤ H 0 from p)
    | succ j ih =>
      rw [pow_succ',Nat.succ_mul j]
      refine (Nat.mul_le_mul_left 2 (ih (by omega))).trans (slow_double H pk _ ?_)
      intro i a
      have b := Nat.mul_le_mul_right k l
      rw [Nat.succ_mul] at b
      exact (loss _ ((Nat.add_lt_add_left a _).trans_le b)).le
  exact ceiling.not_ge (h m le_rfl)

end Front
end BGT.Gap.Power.Rotations
