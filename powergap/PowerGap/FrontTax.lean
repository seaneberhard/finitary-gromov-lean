/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontVisits

/-! The initial loss, the minimum population and the total cost of all coarse records fit simultaneously. -/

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

theorem Base.loss (b : Base t x) (g : Window d h w z) :
    t^(d+h-20)*x^4+x^16*t^d+3*t^d*t^(h-100) ≤ t^(d+h) := by
  have a := b.big
  have l := g.low
  have u : t^(d+h-20)*x^4 ≤ t^(d+h-1) := by
    refine (Nat.mul_le_mul_left _ (b.left_at (by decide))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  have v : x^16*t^d ≤ t^(d+h-1) := by
    refine (Nat.mul_le_mul_right _ (b.left_at (by decide))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  have e : t^d*t^(h-100) ≤ t^(d+h-1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  rw [mul_assoc 3]
  refine le_trans (b:=t^(d+h-1)*5) (by omega)
    ((Nat.mul_le_mul_left _ (by omega : 5 ≤ t)).trans (by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]))

theorem Base.rich (b : Base t x) (g : Window d h w z) :
    4*cardRate x^1500000*(x^16*t^d) ≤ t^(d+h-20) := by
  have l := g.low
  refine (Nat.mul_le_mul b.quota.2 (Nat.mul_le_mul_right _ (b.left_at (by decide)))).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right b.pos (by omega)

theorem Base.total (b : Base t x) (g : Window d h w z) :
    (t^51000000*(2*(t^17)^(z-3000000+1))*t^(d-50900000)+x^16*t^d)*
      cardRate x^1500000 < t^(d+h-20) := by
  have lo := g.size
  have count := g.count
  have step := g.low
  have ht := b.big
  have n : t^51000000*(t^17)^(z-3000000+1)*t^(d-50900000) ≤ t^(d+h-26) := by
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  have oh : x^16*t^d ≤ t^(d+h-26) := by
    refine (Nat.mul_le_mul_right _ (b.left_at (by decide))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  rw [mul_left_comm _ 2, mul_assoc 2]
  have lim := Nat.mul_le_mul (show 2*(t^51000000*(t^17)^(z-3000000+1)*t^(d-50900000))+
    x^16*t^d ≤ 3*t^(d+h-26) by omega) b.quota.1
  refine lim.trans_lt ?_
  rw [mul_assoc,← pow_add,mul_comm]
  exact (Nat.mul_lt_mul_of_pos_left (by omega : 3 < t) (by positivity)).trans_le (by
    rw [← pow_succ]; exact Nat.pow_le_pow_right b.pos (by omega))

end Front
end BGT.Gap.Power.Rotations
