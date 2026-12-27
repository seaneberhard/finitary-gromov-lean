/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWindow

/-! Power comparisons for the auxiliary logarithmic index and the two word lengths. -/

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

variable {i : ℕ}

theorem Base.pos (b : Base t x) : 0 < t := by have := b.big; omega

theorem Base.left_at (b : Base t x) (e : i ≤ 14900000) :
    x^i ≤ t^5 := (Nat.pow_le_pow_right (by have := b.large; omega) e).trans b.left

theorem Base.bounds (b : Base t x) (g : Window d h w z) :
    x^4 ≤ t^d ∧ t^d ≤ (2^x)^14900000 ∧ 80000 ≤ t^d := by
  have top := g.top
  have bot := g.size
  have high := b.big
  refine ⟨(b.left_at (by decide)).trans (Nat.pow_le_pow_right b.pos (by omega)),?_,?_⟩
  · refine le_trans ?_ (Nat.pow_le_pow_left b.right _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right b.pos (by omega)
  exact (by omega : 80000 ≤ t).trans (Nat.le_self_pow (by omega) _)

theorem Base.overhead (b : Base t x) :
    wordRate x^1500000 ≤ (2:ℕ)^(t^6) := by
  have head := b.big
  have e := b.left_at (by decide : 8 ≤ (14900000:ℕ))
  have f : 1 ≤ t^5 := Nat.one_le_iff_ne_zero.mpr (by have := b.pos; positivity)
  unfold wordRate
  rw [← pow_succ',← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (t^5*2)*1500000 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ t^5*t := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ _ _).symm

theorem Base.height (_b : Base t x) (e : i ≤ t) :
    t^i ≤ (2:ℕ)^(t^2) := by
  calc
    _ ≤ (2^t)^i := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ ≤ _ := by
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e)

theorem Base.limits (b : Base t x) (g : Window d h w z) :
    2^(x^8) ≤ (2:ℕ)^(t^(17*w)) ∧ t^d ≤ (2:ℕ)^(t^(17*w)) ∧
    2*(2:ℕ)^(t^(17*w)) ≤ (2:ℕ)^(t^(17*w+1)) := by
  have h := b.big
  have p := g.length
  have e := g.top
  refine ⟨Nat.pow_le_pow_right (by decide) ((b.left_at (by decide)).trans
    (Nat.pow_le_pow_right b.pos (by omega))),
    (b.height (by omega)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right b.pos (by omega))),?_⟩
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))

end Front
end BGT.Gap.Power.Rotations
