/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalPay
public import PowerGap.PackingScale

/-! Set the coarse and fine bit counts so that the next marked cost is much smaller than the current fine count. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

variable {v u D R J : ℕ}

def shadowBits (m v R i : ℕ) := m*(2*v^(R+i))
def wordRate (t : ℕ) := 2*2^(t^8)
def cardRate (t : ℕ) := t^5

theorem shadow_start {m : ℕ} (big : 16 ≤ v) (high : D < R+J) (cap : m ≤ v^D) :
    16*m^2 ≤ shadowBits m v R J := by
  unfold shadowBits
  rw [show 16*m^2 = m*(16*m) by ring]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul big cap).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by omega : 0 < v) high).trans (by omega)

theorem shadow_margin {m : ℕ} (big : 16 ≤ v) (a : AtScale v R i u) (cap : m ≤ v^D) :
    shadowBits m v R (i+1)*v^2 ≤ u^(D+R+4) := by
  have e := a.lower
  unfold shadowBits
  rw [mul_assoc,add_assoc D R,pow_add u D]
  refine Nat.mul_le_mul (cap.trans (Nat.pow_le_pow_left e D)) ?_
  rw [← add_assoc,pow_succ,show 2*(v^(R+i)*v)*v^2 = v^(R+i)*(2*v^3) by ring,pow_add u]
  refine Nat.mul_le_mul a.left ?_
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ v)).trans
    ((by rw [← pow_succ'] : v*v^3 = v^4).trans_le (Nat.pow_le_pow_left e _))

theorem shadow_done (m : ℕ) (a : AtScale v R i u) :
    m*u^R ≤ shadowBits m v R i := Nat.mul_le_mul_left _ a.right

theorem word_rate (t m : ℕ) : m*wordRate t = (m+m)*2^(t^8) := by
  unfold wordRate
  ring

end Sketch
end BGT.Gap.Power.Rotations
