/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProfile

/-! Available length and ambient dimension for a variable product test. -/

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

variable {Q i : ℕ}

theorem Base.bounds_p (b : Base t x) (g : Profile d h w z j r a) :
    x^4 ≤ t^d ∧ t^d ≤ (2^x)^14900000 ∧ 80000 ≤ t^d := by
  have top := g.top
  have bot := g.sizes
  have high := b.big
  refine ⟨(b.left_at (by decide)).trans (Nat.pow_le_pow_right b.pos (by omega)),?_,?_⟩
  · refine le_trans ?_ (Nat.pow_le_pow_left b.right _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right b.pos (by omega)
  exact (by omega : 80000 ≤ t).trans (Nat.le_self_pow (by omega) _)

theorem Base.limits_p (b : Base t x) (g : Profile d h w z j r a) :
    2^(x^8) ≤ (2:ℕ)^(t^(j*w)) ∧ t^d ≤ (2:ℕ)^(t^(j*w)) ∧
    2*(2:ℕ)^(t^(j*w)) ≤ (2:ℕ)^(t^(j*w+1)) := by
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

theorem Base.endpt_p (b : Base t x) (g : Profile d h w z j r a) :
    (t^d)^3 < (t^j/2)^16000000*t^(d+h-20) := by
  have hi := g.top
  have lo := b.big
  have a : t^16 ≤ t^j/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact (Nat.mul_le_mul_left _ (by omega : 2 ≤ t)).trans
      ((pow_succ t 16).symm.le.trans (Nat.pow_le_pow_right b.pos g.index))
  have c : (t^d)^3 < (t^16)^16000000 := by
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact c.trans_le ((Nat.pow_le_pow_left a _).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem Base.fine_p (b : Base t x) (g : Profile d h w z j r a) :
    8*t^(j*w+1) + x^7 ≤ 2^(x^2) := by
  have large := b.large
  have hi : t^(j*w+1) ≤ (2^x)^6000000 := by
    refine le_trans ?_ (Nat.pow_le_pow_left b.right _)
    rw [← pow_mul,mul_comm 5]
    exact Nat.pow_le_pow_right b.pos g.period
  have low : x^7 ≤ (2^x)^6000000 :=
    (b.left_at (by decide)).trans (b.right.trans (Nat.le_self_pow (by decide) _))
  have many : 9 ≤ (2:ℕ)^x := by
    exact (by decide : 9 ≤ (2:ℕ)^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ (2^x)^6000000*9 := by omega
    _ ≤ (2^x)^6000000*2^x := Nat.mul_le_mul_left _ many
    _ = (2^x)^(6000000+1) := (pow_succ _ _).symm
    _ ≤ (2^x)^x := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = _ := by rw [← pow_mul,sq x]

theorem Base.products_p (b : Base t x) (g : Profile d h w z j r a) :
    wordRate x^1500000*2^(t^(j*w))*t^(d-r) ≤ ((2:ℕ)^(t^(j*w)))^2 ∧
    2*wordRate x^1500000 ≤ ((2:ℕ)^(t^(j*w)))^2 := by
  have h := b.big
  have d₀ := g.top
  have d₁ := g.sizes
  have a := g.length
  have t₀ : 2 ≤ t^(d-r) :=
    le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by omega) t)
  have small : wordRate x^1500000*t^(d-r) ≤ (2:ℕ)^(t^(j*w)) := by
    refine le_trans (Nat.mul_le_mul b.overhead (b.height (by omega : d-r ≤ t))) ?_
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
