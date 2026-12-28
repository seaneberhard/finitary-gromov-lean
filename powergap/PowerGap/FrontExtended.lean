/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLayerSize

/-! The geometric schedule in dimensions up to a larger power of the base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

structure ExtendedShape (d r a : ℕ) : Prop where
  small : r ≤ d
  top : d ≤ 119999999
  speed : 3 ≤ a

theorem ExtendedShape.equal (g : ExtendedShape d r a) (t : ℕ) :
    t^d = rounds_p t d r*t^r := by
  rw [rounds_p,← pow_add,Nat.sub_add_cancel g.small]

theorem ExtendedShape.ready (g : ExtendedShape d r a) (b : Base t x) : t^d ≤ slots_p t d r*t^r := by
  rw [g.equal t]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ b.pos)

theorem ExtendedShape.huge (g : ExtendedShape d r a) (b : Base t x) :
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

def extendedSchedule (b : Base t x) (g : ExtendedShape d r a) : Schedule (t^d) 1 (t^r) 0 :=
  geometric (j:=slots_p t d r) (z:=speed_p t a) (D:=3)
    (by have := b.pos; positivity) (by decide) (by have := b.pos; positivity)
    (by simp) (g.ready b) (g.huge b) (by norm_num)

theorem ExtendedShape.fast (g : ExtendedShape d r a) (b : Base t x) : 80000 ≤ speed_p t a :=
  tower_big (by have := b.big; omega) _ (by have := g.speed; omega)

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

theorem ExtendedShape.start (g : ExtendedShape d r a) (b : Base t x) (limit : a+(d-r)+2 ≤ h) :
    (tower t h)⁻¹ ≤ (extendedSchedule b g).δ i := by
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

theorem ExtendedShape.end (g : ExtendedShape d r a) (b : Base t x) (idx : i*t^r < t^d)
    (pos : 0 < α) (reach : α ≤ tower t (a+(d-r))) :
    (extendedSchedule b g).τ i ≤ (α^24)⁻¹/4 := by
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

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem ExtendedShape.ratio (g : ExtendedShape d r a) (b : Base t x) (i : ℕ) :
    2*(extendedSchedule b g).δ i ≤ (extendedSchedule b g).τ i ∧
    tower t (a-1)*(extendedSchedule b g).δ i ≤ (extendedSchedule b g).τ i := by
  have high := g.fast b
  have pos : 0 < speed_p t a := by linarith
  have u := b.big
  have s : 3 ≤ tower t (a-1) :=
    le_trans (by norm_num : (3:ℝ) ≤ 80000) (tower_big (by omega) _ (by have := g.speed; omega))
  have large : 3*tower t (a-1) ≤ speed_p t a :=
    (mul_le_mul_of_nonneg_right s (tower_pos _ _).le).trans ((sq _).symm.le.trans
      (tower_raise (by omega) (by have := g.speed; omega) (by omega)))
  suffices strong : tower t (a-1)*gap (slots_p t d r) (speed_p t a) i ≤
      cut (slots_p t d r) (speed_p t a) i by
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [s] : 2 ≤ tower t (a-1))
      (by unfold gap; positivity : 0 ≤ gap (slots_p t d r) (speed_p t a) i)).trans strong,strong⟩
  rw [gap,cut,← mul_div_assoc,← mul_assoc,mul_comm _ 3,pow_succ' (speed_p t a) i]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right large
    (by positivity)) (by positivity)

theorem ExtendedShape.ready_at (g : ExtendedShape d r a) (b : Base t x) (idx : i*t^r < t^d)
    (enough : j*w+1 ≤ a+(d-r)) :
    2*(extendedSchedule b g).δ i ≤ (extendedSchedule b g).τ i ∧
    (extendedSchedule b g).τ i ≤ ((duration_p t w j:ℝ)^24)⁻¹/4 := by
  refine ⟨(g.ratio b i).1,g.end b idx (by unfold duration_p; positivity) ?_⟩
  rw [duration_p,Nat.cast_pow,Nat.cast_ofNat,tower]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right b.pos enough)

end

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem ExtendedShape.precise (g : ExtendedShape d r a) (b : Base t x) (idx : i*t^r < t^d)
    (enough : j*w+2 ≤ a+(d-r)) (big : 80000 ≤ (duration_p t w j:ℝ)) :
    2*(extendedSchedule b g).δ i ≤ (extendedSchedule b g).τ i ∧
    (extendedSchedule b g).τ i ≤ ((duration_p t w j:ℝ)^24)⁻¹/4096 := by
  have ht := b.big
  have hp : 0 < (duration_p t w j:ℝ) := by linarith
  have lim : (duration_p t w j:ℝ)^2 ≤ tower t (a+(d-r)) := by
    rw [duration_p,Nat.cast_pow,Nat.cast_ofNat,tower,← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    refine (Nat.mul_le_mul_left _ (by omega : 2 ≤ t)).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right b.pos enough
  have large : 80000 ≤ (duration_p t w j:ℝ)^24 :=
    big.trans (le_self_pow₀ (by linarith only [big]) (by decide))
  refine ⟨(g.ratio b i).1,(g.end b idx (by positivity) lim).trans ?_⟩
  rw [← pow_mul,mul_comm (2:ℕ) 24,pow_mul]
  let z := (duration_p t w j:ℝ)^24
  have zp : 0 < z := by unfold z; positivity
  change (z^2)⁻¹/4 ≤ z⁻¹/4096
  have zl : 80000 ≤ z := large
  field_simp
  linarith only [zl]

variable {a' r' d' e' : ℕ}

theorem ExtendedShape.next_size (g : ExtendedShape d r a) (y : ExtendedShape d' r' a') (b : Base t x)
    (big : 80000 ≤ (duration_p t w j:ℝ)) (enough : j*w+2 ≤ a+(d-r))
    (ratio : a'+(d'-r')+2 ≤ a+(d-r))
    (hi : z ≤ r) (lo : r ≤ d') (part : e'+1 ≤ z)
    (cap : σ ≤ ((duration_p t w j:ℝ)^24)⁻¹)
    (fit : ((duration_p t w j:ℝ)^24)⁻¹ ≤ 1024*σ) :
    LayerSize (extendedSchedule b g) (t^d') (t^z) (t^e') (duration_p t w j)
      ((extendedSchedule b y).δ 0) σ := by
  have ht := b.big
  have tp := b.pos
  refine ⟨by exact_mod_cast big,cap,Nat.pow_le_pow_right tp hi,Nat.pow_le_pow_right tp lo,
    ?_,by positivity,?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp part))
  intro i idx
  obtain ⟨u,v⟩ := g.precise b idx enough big
  refine ⟨u,by linarith only [v,fit],?_⟩
  let h := a+(d-r)
  have start := y.start (i:=0) (h:=h) b ratio
  have w := g.end b idx (tower_pos t h) le_rfl
  have pos := tower_pos t h
  have le : tower t h ≤ (tower t h)^24 := le_self_pow₀ (tower_one _ _) (by decide)
  have small := (inv_le_inv₀ (by positivity) pos).mpr le
  exact le_trans (by linarith only [w,small,inv_nonneg.mpr pos.le]) start

end Front
end BGT.Gap.Power.Rotations
