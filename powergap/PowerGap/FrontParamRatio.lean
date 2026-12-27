/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontParamSchedule

/-! Explicit power over the lift error at every surviving block. -/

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

theorem use_length_p (b : Base t x) (g : Profile d h w z j r a) :
    (duration_p t w j)^4*2 ≤ (2:ℕ)^(t^(h-1)) := by
  have u := b.big
  have m := g.room
  have a : 1 ≤ t^(j*w+1) := Nat.one_le_iff_ne_zero.mpr (by have := b.pos; positivity)
  unfold duration_p
  rw [← pow_mul,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  exact (show t^(j*w+1)*4+1 ≤ t^(j*w+1)*5 by omega).trans
    ((Nat.mul_le_mul_left _ (by omega : 5 ≤ t)).trans
      ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right b.pos (by omega))))

theorem run_limit_p (b : Base t x) (g : Profile d h w z j r a) :
    (speed_p t a)^(slots_p t d r+2) ≤ tower t (h-2) := by
  have high := b.big
  have m := g.split
  have ht := b.pos
  have len : slots_p t d r+2 ≤ t^(d-r+2) := by
    unfold slots_p rounds_p
    rw [← pow_succ,show d-r+2=d-r+1+1 by omega,pow_succ t (d-r+1)]
    have u : 1 ≤ t^(d-r+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact (show t^(d-r+1)+2 ≤ t^(d-r+1)*3 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  unfold speed_p tower
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  exact (Nat.mul_le_mul_left _ len).trans
    ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right ht (by omega)))

theorem runner_ratio_p (b : Base t x) (g : Profile d h w z j r a) : 3*tower t (a-1) ≤ speed_p t a := by
  have h := b.big
  have s : 3 ≤ tower t (a-1) :=
    le_trans (by norm_num : (3:ℝ) ≤ 80000) (tower_big (by omega) _ (by have := g.speed; omega))
  unfold speed_p
  exact (mul_le_mul_of_nonneg_right s (tower_pos _ _).le).trans ((sq _).symm.le.trans
    (tower_raise (by omega) (by have := g.speed; omega) (by omega)))

theorem margins_p (b : Base t x) (g : Profile d h w z j r a) (idx : i*t^r < t^d) :
    (tower t (h-2))⁻¹ ≤ (schedule_p b g).δ i ∧
    tower t (a-1) * (schedule_p b g).δ i ≤ (schedule_p b g).τ i ∧
    (schedule_p b g).τ i ≤ ((duration_p t w j:ℝ)^24)⁻¹ := by
  have high := runner_big_p b g
  have pos : 0 < speed_p t a := by linarith
  have one := one_le_pow₀ (show 1 ≤ speed_p t a by linarith) (n:=i)
  refine ⟨?_,?_,(max_error_p b g idx).2⟩
  · change _ ≤ gap (slots_p t d r) (speed_p t a) i
    refine ((inv_le_inv₀ (tower_pos _ _) (by positivity)).mpr (run_limit_p b g)).trans ?_
    rw [gap,← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [one]) (by positivity)
  change tower t (a-1) * gap (slots_p t d r) (speed_p t a) i ≤ cut (slots_p t d r) (speed_p t a) i
  rw [gap,cut,← mul_div_assoc,← mul_assoc,mul_comm _ 3,pow_succ' (speed_p t a) i]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (runner_ratio_p b g)
    (by positivity)) (by positivity)

theorem paid_margin_p (b : Base t x) (g : Profile d h w z j r a) (idx : i*t^r < t^d) :
    2*(schedule_p b g).δ i ≤ (schedule_p b g).τ i ∧
      (schedule_p b g).τ i ≤ ((duration_p t w j:ℝ)^24)⁻¹ := by
  obtain ⟨h,ratio,c⟩ := margins_p b g idx
  have z : 0 ≤ (schedule_p b g).δ i := le_trans (inv_nonneg.mpr (tower_pos _ _).le) h
  have v : 2 ≤ tower t (a-1) := le_trans (by norm_num : (2:ℝ) ≤ 80000)
    (tower_big (by have := b.big; omega) _ (by have := g.speed; omega))
  exact ⟨(mul_le_mul_of_nonneg_right v z).trans ratio,c⟩


end Front
end BGT.Gap.Power.Rotations
