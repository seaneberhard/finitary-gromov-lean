/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontParamChoice
public import PowerGap.FrontPairGrid
public import PowerGap.FrontPairCost

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! Reserve bits for one more local transfer and for both splitting trees. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem Base.twin_loss (b : Base t x) (g : Profile d h w z j r a) :
    t^(d+h-20)*x^4+x^16*t^d+6*t^d*t^(h-100) ≤ t^(d+h) := by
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
  rw [mul_assoc 6]
  refine le_trans (b:=t^(d+h-1)*8) (by omega)
    ((Nat.mul_le_mul_left _ (by omega : 8 ≤ t)).trans (by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]))

theorem Base.twin_total (b : Base t x) (g : Profile d h w z j r a) :
    (t^(j*3000000)*(2*(t^j)^(z-3000000+1))*t^(d-r)+(t^d*t^(h-70)*x^4+x^16*t^d))*
      cardRate x^1500000 < t^(d+h-20) := by
  have lo := g.sizes
  have count := g.count
  have step := g.low
  have ht := b.big
  have n : t^(j*3000000)*(t^j)^(z-3000000+1)*t^(d-r) ≤ t^(d+h-26) := by
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  have oh : x^16*t^d ≤ t^(d+h-26) := by
    refine (Nat.mul_le_mul_right _ (b.left_at (by decide))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  have tax : t^d*t^(h-70)*x^4 ≤ t^(d+h-26) := by
    refine (Nat.mul_le_mul_left _ (b.left_at (by decide))).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  rw [mul_left_comm _ 2, mul_assoc 2]
  have lim := Nat.mul_le_mul (show 2*(t^(j*3000000)*(t^j)^(z-3000000+1)*t^(d-r))+
    (t^d*t^(h-70)*x^4+x^16*t^d) ≤ 4*t^(d+h-26) by omega) b.quota.1
  refine lim.trans_lt ?_
  rw [mul_assoc,← pow_add,mul_comm]
  exact (Nat.mul_lt_mul_of_pos_left (by omega : 4 < t) (by positivity)).trans_le (by
    rw [← pow_succ]; exact Nat.pow_le_pow_right b.pos (by omega))

end

/-! Duration and extra loss of the second transfer. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem Base.twin_time (b : Base t x) (g : Profile d h w z j r a) :
    4*(2^(x^8))^2 ≤ duration_p t w j := by
  have h := b.big
  have low : 1 ≤ t^(j*w) := Nat.one_le_iff_ne_zero.mpr (by have := b.pos; positivity)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (b.limits_p g).1 _)).trans ?_
  unfold duration_p
  rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_add,pow_succ t (j*w)]
  exact Nat.pow_le_pow_right (by decide)
    ((show 2+t^(j*w)*2 ≤ t^(j*w)*4 by omega).trans (Nat.mul_le_mul_left _ (by omega)))

theorem Base.twin_last (b : Base t x) (g : Profile d h w z j r a) :
    t^d*t^(h-100)+(t^d*t^(h-100)*x^4+x^16*t^d) ≤ t^d*t^(h-70) := by
  have hi := b.big
  have lo := g.low
  have u : t^d*t^(h-100) ≤ t^(d+(h-71)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  have v : t^d*t^(h-100)*x^4 ≤ t^(d+(h-71)) := by
    refine (Nat.mul_le_mul_left _ (b.left_at (by decide))).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  have m : x^16*t^d ≤ t^(d+(h-71)) := by
    refine (Nat.mul_le_mul_right _ (b.left_at (by decide))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right b.pos (by omega)
  rw [← pow_add _ d (h-70)]
  exact (le_trans (b:=t^(d+(h-71))*3) (by omega)
    ((Nat.mul_le_mul_left _ (by omega : 3 ≤ t)).trans (by
      rw [← pow_succ]; exact Nat.pow_le_pow_right b.pos (by omega))))

end

/-! A second splitting scale, independent of the size cutoff used for product covers. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

structure Shape (d r a : ℕ) : Prop where
  small : r ≤ d
  top : d ≤ 74000000
  speed : 3 ≤ a

theorem Shape.equal (g : Shape d r a) (t : ℕ) :
    t^d = rounds_p t d r*t^r := by
  rw [rounds_p,← pow_add,Nat.sub_add_cancel g.small]

theorem Shape.ready (g : Shape d r a) (b : Base t x) : t^d ≤ slots_p t d r*t^r := by
  rw [g.equal t]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ b.pos)

theorem Shape.huge (g : Shape d r a) (b : Base t x) :
    80000*((t^d:ℕ):ℝ) ≤ speed_p t a := by
  have h := b.big
  have max := g.top
  have le : 80000*t^d ≤ (2:ℕ)^(t^a) := by
    have fit : 80000*t^d ≤ t^(d+1) := by
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact fit.trans ((b.height (by omega : d+1 ≤ t)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right b.pos (le_trans (by decide : 2 ≤ (3:ℕ)) g.speed))))
  unfold speed_p tower
  exact_mod_cast le

def splitSchedule (b : Base t x) (g : Shape d r a) : Schedule (t^d) 1 (t^r) 0 :=
  geometric (j:=slots_p t d r) (z:=speed_p t a) (D:=3)
    (by have := b.pos; positivity) (by decide) (by have := b.pos; positivity)
    (by simp) (g.ready b) (g.huge b) (by norm_num)

theorem Shape.fast (g : Shape d r a) (b : Base t x) : 80000 ≤ speed_p t a :=
  tower_big (by have := b.big; omega) _ (by have := g.speed; omega)

theorem speed_many : speed_p t a ^ rounds_p t d r = tower t (a+(d-r)) := by
  rw [speed_p,rounds_p,tower,tower,← pow_mul,← pow_add]

end

/-! The smallest initial tolerance and the largest tested tolerance. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem Shape.start (g : Shape d r a) (b : Base t x) (limit : a+(d-r)+2 ≤ h) :
    (tower t h)⁻¹ ≤ (splitSchedule b g).δ i := by
  have high := b.big
  have ht := b.pos
  have len : slots_p t d r+2 ≤ t^(d-r+2) := by
    unfold slots_p rounds_p
    rw [← pow_succ,show d-r+2=d-r+1+1 by omega,pow_succ t (d-r+1)]
    have u : 1 ≤ t^(d-r+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact (show t^(d-r+1)+2 ≤ t^(d-r+1)*3 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have cost : (speed_p t a)^(slots_p t d r+2) ≤ tower t h := by
    unfold speed_p tower
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    exact (Nat.mul_le_mul_left _ len).trans
      ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right ht (by omega)))
  have big := g.fast b
  have pos : 0 < speed_p t a := by linarith
  have one := one_le_pow₀ (show 1 ≤ speed_p t a by linarith) (n:=i)
  change _ ≤ gap (slots_p t d r) (speed_p t a) i
  refine ((inv_le_inv₀ (tower_pos _ _) (by positivity)).mpr cost).trans ?_
  rw [gap,← one_div]
  exact div_le_div_of_nonneg_right (by linarith only [one]) (by positivity)

theorem Shape.end (g : Shape d r a) (b : Base t x) (idx : i*t^r < t^d)
    (pos : 0 < α) (reach : α ≤ tower t (a+(d-r))) :
    (splitSchedule b g).τ i ≤ (α^24)⁻¹/4 := by
  have stage := index_bound (g.equal t).le idx
  have high := b.big
  have fast := g.fast b
  have p : 0 < speed_p t a := by linarith
  have room := Nat.mul_le_mul_left (rounds_p t d r) (by omega : 25 ≤ t)
  change cut (slots_p t d r) (speed_p t a) i ≤ _
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (b:=cut (slots_p t d r) (speed_p t a) (i+1)) ?_ ?_
  · rw [cut,cut,div_mul_eq_mul_div,pow_succ _ (i+1)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
  rw [← speed_many] at reach
  exact cut_max (by linarith) pos reach (by unfold slots_p; omega)

end

end Front
end BGT.Gap.Power.Rotations
