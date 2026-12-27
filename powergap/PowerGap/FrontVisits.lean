/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRanges

/-! Word counts grow faster than the coarse volume bound over the required search interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

theorem Base.steps (b : Base t x) (w : ℕ) :
    (((2:ℕ)^(t^(17*w)))^2)^16000000 ≤ 2^(t^(17*w+1)) := by
  have h := b.big
  rw [← pow_mul,← pow_mul,pow_succ t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem Base.endpt (b : Base t x) (g : Window d h w z) :
    (t^d)^3 < (t^17/2)^16000000*t^(d+h-20) := by
  have hi := g.top
  have lo := b.big
  have a : t^16 ≤ t^17/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact (Nat.mul_le_mul_left _ (by omega : 2 ≤ t)).trans_eq (pow_succ t 16).symm
  have c : (t^d)^3 < (t^16)^16000000 := by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact c.trans_le ((Nat.pow_le_pow_left a _).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem Base.quota (b : Base t x) :
    cardRate x^1500000 ≤ t^5 ∧ 4*cardRate x^1500000 ≤ t^17 := by
  have h := b.big
  have a : cardRate x^1500000 ≤ t^5 := by
    unfold cardRate
    rw [← pow_mul]
    exact b.left_at (by decide)
  refine ⟨a,?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul a (by omega : 4 ≤ t)).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right b.pos (by decide)))

end Front
end BGT.Gap.Power.Rotations
