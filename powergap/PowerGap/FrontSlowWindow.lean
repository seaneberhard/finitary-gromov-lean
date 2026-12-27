/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSlow

/-! A sufficiently long interval with explicit endpoints and a polynomial relative saving. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


def expandAt (t : ℕ) := heightN t 1000000
def testCount (t : ℕ) := t^20000000

theorem span_window (t : ℕ) :
    expandAt t^(t^2*testCount t) = heightN t 21000002 := by
  rw [expandAt,heightN,heightN,testCount,← pow_mul,← pow_add,← pow_add]

theorem cost_under (g : ProbeSpace t) :
    t^139220000 < 2^(t^2) := by
  have b := g.large
  have u : 0 < 139220000 := by decide
  refine (Nat.pow_lt_pow_left (Nat.lt_two_pow_self : t < 2^t) u.ne').trans_le ?_
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem slow_window (g : ProbeSpace t) (f : ℕ → ℕ) (pos : 0 < f 1)
    (cap : ∀ m, f m ≤ t^139220000) :
    ∃ n : ℕ, 0 < n ∧ expandAt t*n ≤ heightN t 21000002 ∧
      testCount t*f (expandAt t*n) ≤ (testCount t+1)*f n := by
  have b := g.large
  let H := fun i : ℕ => f (expandAt t^i)
  have q : 0 < expandAt t := height_pos _ _
  obtain ⟨i,a,r⟩ := slow_interval H (by unfold testCount;positivity : 0 < testCount t)
    (by simpa [H] using pos) ((cap _).trans_lt (cost_under g))
  refine ⟨expandAt t^i,pow_pos q _,?_,?_⟩
  · rw [← pow_succ',← span_window]
    exact Nat.pow_le_pow_right q a
  rw [← pow_succ']
  exact r

end Front
end BGT.Gap.Power.Rotations
