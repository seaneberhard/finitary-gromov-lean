/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRanges

/-! Fitting the local grid precision and the length overhead at a fixed number of levels. -/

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

theorem Base.fine (b : Base t x) (g : Window d h w z) :
    8*t^(17*w+1) + x^7 ≤ 2^(x^2) := by
  have large := b.large
  have hi : t^(17*w+1) ≤ (2^x)^5200000 := by
    refine le_trans ?_ (Nat.pow_le_pow_left b.right _)
    rw [← pow_mul,mul_comm 5]
    exact Nat.pow_le_pow_right b.pos g.period
  have low : x^7 ≤ (2^x)^5200000 :=
    (b.left_at (by decide)).trans (b.right.trans (Nat.le_self_pow (by decide) _))
  have many : 9 ≤ (2:ℕ)^x := by
    exact (by decide : 9 ≤ (2:ℕ)^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ (2^x)^5200000*9 := by omega
    _ ≤ (2^x)^5200000*2^x := Nat.mul_le_mul_left _ many
    _ = (2^x)^(5200000+1) := (pow_succ _ _).symm
    _ ≤ (2^x)^x := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = _ := by rw [← pow_mul,sq x]

theorem Base.products (b : Base t x) (g : Window d h w z) :
    wordRate x^1500000*2^(t^(17*w))*t^(d-50900000) ≤ ((2:ℕ)^(t^(17*w)))^2 ∧
    2*wordRate x^1500000 ≤ ((2:ℕ)^(t^(17*w)))^2 := by
  have h := b.big
  have d₀ := g.top
  have d₁ := g.size
  have a := g.length
  have t₀ : 2 ≤ t^(d-50900000) :=
    le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by omega) t)
  have small : wordRate x^1500000*t^(d-50900000) ≤ (2:ℕ)^(t^(17*w)) := by
    refine le_trans (Nat.mul_le_mul b.overhead (b.height (by omega : d-50900000 ≤ t))) ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have g₀ : t^2 ≤ t^6 := Nat.pow_le_pow_right b.pos (by decide)
    exact (show t^6+t^2 ≤ t^6*2 by omega).trans ((Nat.mul_le_mul_left _ (by omega : 2 ≤ t)).trans
      ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right b.pos (by omega))))
  constructor
  · rw [mul_right_comm,sq]
    exact Nat.mul_le_mul_right _ small
  rw [mul_comm]
  exact ((Nat.mul_le_mul_left _ t₀).trans small).trans (Nat.le_self_pow (by decide) _)

end Front
end BGT.Gap.Power.Rotations
