/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Selection

/-! Decreasing a block by a power depending on its logarithmic size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

variable {u d f e : ℕ} {a : ℕ → ℕ}

def RankSteps (a : ℕ → ℕ) : Prop := ∀ j k, j ≤ k → a k + j ≤ a j + k

def blockDepth (u : ℕ) (a : ℕ → ℕ) (d : ℕ) : ℕ :=
  let e := Nat.log u d
  (e+1)*u^(e+1-a e) + d / u^(a e)

theorem depth_digits (base : 1 < u) (x : Nat.log u d = e) :
    d / u^(a e) < u^(e+1-a e) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  exact (x ▸ Nat.lt_pow_succ_log_self base d : d < u^(e+1)).trans_le
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem depth_positive (base : 1 < u) (a : ℕ → ℕ) (d : ℕ) :
    0 < blockDepth u a d := by
  unfold blockDepth
  dsimp
  positivity

theorem depth_falls (base : 1 < u) (slope : RankSteps a) (loss : f + u^(a (Nat.log u d)) ≤ d) :
    blockDepth u a f < blockDepth u a d := by
  have h := Nat.log_mono_right (show f ≤ d by omega) (b := u)
  unfold blockDepth
  dsimp
  rcases h.eq_or_lt with m|m
  · rw [m,add_lt_add_iff_left]
    have p := Nat.div_le_div_right (c := u^(a (Nat.log u d))) loss
    rw [Nat.add_div_right _ (by positivity)] at p
    exact p
  have c := depth_digits (a := a) base (rfl : Nat.log u f = _)
  have r := slope _ _ m.le
  have n : u^(Nat.log u f+1-a (Nat.log u f)) ≤ u^(Nat.log u d+1-a (Nat.log u d)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  refine lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
  refine (Nat.add_lt_add_left c _).trans_le ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul (by omega) n

end BGT.Gap.Power.Rotations
