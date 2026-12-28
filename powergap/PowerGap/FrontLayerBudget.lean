/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietCount
public import PowerGap.FrontTwinCost

/-! Length and loss bounds for up to six successive scales. -/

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

theorem Base.layer_time (b : Base t x) (g : Profile d h w z j r a) (steps : i ≤ 5) :
    2^(x^8)*(4*2^(x^8))^i ≤ duration_p t w j := by
  have h := b.big
  have low : 1 ≤ t^(j*w) := Nat.one_le_iff_ne_zero.mpr (by have := b.pos; positivity)
  have lim := (b.limits_p g).1
  refine (Nat.mul_le_mul lim ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 lim) i).trans
    (Nat.pow_le_pow_right (by positivity) steps))).trans ?_
  unfold duration_p
  rw [show (4:ℕ)=2^2 by decide,← pow_add,← pow_mul,← pow_add,pow_succ t (j*w)]
  exact Nat.pow_le_pow_right (by decide)
    ((show t^(j*w)+(2+t^(j*w))*5 ≤ t^(j*w)*16 by omega).trans
      (Nat.mul_le_mul_left _ (by omega)))

theorem Base.layer_loss {c : ℕ} (cnt : c ≤ 18) (b : Base t x) (g : Profile d h w z j r a) :
    t^(d+h-20)*x^4+x^16*t^d+c*t^d*t^(h-100) ≤ t^(d+h) := by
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
  rw [mul_assoc c]
  have := Nat.mul_le_mul_right (t^d*t^(h-100)) cnt
  refine le_trans (b:=t^(d+h-1)*20) (by omega)
    ((Nat.mul_le_mul_left _ (by omega : 20 ≤ t)).trans (by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]))

theorem Base.layer_cost (b : Base t x) (g : Profile d h w z j r a) (steps : i ≤ 5) :
    pathCost x (t^d) (t^d*t^(h-100)) i ≤ t^d*t^(h-70) := by
  have hi := b.big
  have lo := g.low
  have tp := b.pos
  suffices pathCost x (t^d) (t^d*t^(h-100)) i ≤ t^(d+(h-100)+6*i) by
    rw [← pow_add t d (h-70)]
    exact this.trans (Nat.pow_le_pow_right tp (by omega))
  clear steps
  induction i with
  | zero =>
    rw [pathCost.eq_def,← pow_add]
    simp
  | succ i ih =>
    rw [pathCost.eq_def]
    change t^d*t^(h-100)+(pathCost x (t^d) (t^d*t^(h-100)) i*x^4+x^16*t^d) ≤ _
    let e := d+(h-100)+6*i+5
    have A : t^d*t^(h-100) ≤ t^e := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right tp (by unfold e; omega)
    have B : pathCost x (t^d) (t^d*t^(h-100)) i*x^4 ≤ t^e :=
      (Nat.mul_le_mul ih (b.left_at (by decide))).trans_eq (pow_add _ _ _).symm
    have C : x^16*t^d ≤ t^e := by
      refine (Nat.mul_le_mul_right _ (b.left_at (by decide))).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right tp (by unfold e; omega)
    have L := Nat.mul_le_mul_left (t^e) (by omega : 3 ≤ t)
    rw [← pow_succ,show e+1=d+(h-100)+6*(i+1) by unfold e; omega] at L
    omega

end Front
end BGT.Gap.Power.Rotations
