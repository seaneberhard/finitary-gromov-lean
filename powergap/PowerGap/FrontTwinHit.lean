/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwinCost

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! Preserve the ratio of the cut tolerance to the accumulated error on each block. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem Shape.ratio (g : Shape d r a) (b : Base t x) (i : ℕ) :
    2*(splitSchedule b g).δ i ≤ (splitSchedule b g).τ i ∧
    tower t (a-1)*(splitSchedule b g).δ i ≤ (splitSchedule b g).τ i := by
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

theorem Shape.ready_at (g : Shape d r a) (b : Base t x) (idx : i*t^r < t^d)
    (enough : j*w+1 ≤ a+(d-r)) :
    2*(splitSchedule b g).δ i ≤ (splitSchedule b g).τ i ∧
    (splitSchedule b g).τ i ≤ ((duration_p t w j:ℝ)^24)⁻¹/4 := by
  refine ⟨(g.ratio b i).1,g.end b idx (by unfold duration_p; positivity) ?_⟩
  rw [duration_p,Nat.cast_pow,Nat.cast_ofNat,tower]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right b.pos enough)

end

/-! Numerical scales for two successive searches in the same original family. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem first_shape : Shape 59813600 58150000 25514000 := by
  constructor <;> decide

theorem second_shape : Shape 58260000 53935000 22852000 := by
  constructor <;> decide

theorem twin_profile :
    Profile 59813600 27188000 1506598 4506600 18 53934999 21302000 := by
  constructor <;> decide

theorem twin_tiers (b : Base t x) :
    Tiers (splitSchedule b first_shape) (splitSchedule b second_shape) (t^54000000)
      (t^53934999) (duration_p t 1506598 18) (((duration_p t 1506598 18:ℝ)^24)⁻¹) := by
  have large := b.big
  have tp := b.pos
  refine ⟨by exact_mod_cast (b.span_p twin_profile).casts.2.2.2.1,le_rfl,
    Nat.pow_le_pow_right tp (by decide),Nat.pow_le_pow_right tp (by decide),
    Nat.pow_le_pow_right tp (by decide),?_,by positivity,?_,?_⟩
  · rw [show 53935000=53934999+1 by decide,pow_succ' t 53934999]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro i hi
    exact second_shape.ready_at b hi (by decide)
  intro i hi
  obtain ⟨u,v⟩ := first_shape.ready_at (w:=1506598) (j:=18) b hi (by decide)
  refine ⟨u,v,?_⟩
  have start := second_shape.start (i:=0) (h:=27177002) b (by decide)
  have mid : tower t 27177002 ≤ tower t (25514000+(59813600-58150000)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right tp (by decide))
  have w := first_shape.end b hi (tower_pos _ _) mid
  have z := tower_pos t 27177002
  have le : tower t 27177002 ≤ (tower t 27177002)^24 :=
    le_self_pow₀ (tower_one _ _) (by decide)
  have small := (inv_le_inv₀ (by positivity) z).mpr le
  exact le_trans (by linarith only [w,small,inv_nonneg.mpr z.le]) start

end

/-! The root contradiction forces either the lower or the upper block. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

variable [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
    {G : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

theorem Case.twin_hit (prior : Prior Q 1506598 4506600) (b : Base t x)
    (floor : Q ≤ t) (v : Case G W (2^(t^27187999)) (t^59813600) l c)
    (cost : t^87001600 ≤ l) :
    Hit (splitSchedule b second_shape) (t^54000000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule b first_shape) (t^58260000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) := by
  have g := twin_profile
  have s := b.span_p g
  have len := use_length_p b g
  have base : duration_p t 1506598 18 ≤ 2^(t^27187999) :=
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans len)
  exact (build_grid_p prior g b floor).both_tiers v s.time_fit.1 len (b.twin_time g)
    (lt_of_lt_of_le (by have := b.pos; positivity) cost) (fits_count_p t g).le
    (twin_tiers b) s.other.1
    (freeze_fit s.casts.2.2.2.1 (by exact_mod_cast base)) s.other.2
    s.casts.2.2.2.2 s.comparison (b.twin_total g) ((b.twin_loss g).trans cost) (b.twin_last g)

end

end Front
end BGT.Gap.Power.Rotations
