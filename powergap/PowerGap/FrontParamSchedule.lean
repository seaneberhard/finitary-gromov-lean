/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontParamGrid

/-! Reserving a geometric tolerance ratio on each selected branch. -/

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

def rounds_p (t d r : ℕ) := t^(d-r)
def slots_p (t d r : ℕ) := rounds_p t d r*t
def speed_p (t a : ℕ) := tower t a

theorem fits_count_p (t : ℕ) (g : Profile d h w z j r a) :
    t^d = rounds_p t d r*t^r := by
  have u := g.sizes
  rw [rounds_p,← pow_add,Nat.sub_add_cancel (by omega)]

theorem Base.slots_fit_p (b : Base t x) (g : Profile d h w z j r a) :
    t^d ≤ slots_p t d r*t^r := by
  rw [fits_count_p t g]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ b.pos)

theorem Base.runner_huge_p (b : Base t x) (g : Profile d h w z j r a) :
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

theorem Base.run_lower_p (b : Base t x) (g : Profile d h w z j r a) :
    (duration_p t w j:ℝ) ≤ speed_p t a ^ rounds_p t d r := by
  rw [duration_p,Nat.cast_pow,Nat.cast_ofNat,speed_p,tower,rounds_p,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right b.pos g.reaches)

def schedule_p (b : Base t x) (g : Profile d h w z j r a) :
    Schedule (t^d) 1 (t^r) 0 :=
  geometric (j:=slots_p t d r) (z:=speed_p t a) (D:=3)
    (by have := b.pos; positivity) (by decide) (by have := b.pos; positivity)
    (by simp) (b.slots_fit_p g) (b.runner_huge_p g) (by norm_num)

theorem runner_big_p (b : Base t x) (g : Profile d h w z j r a) : 80000 ≤ speed_p t a :=
  tower_big (by have := b.big; omega) _ (by have := g.speed; omega)

theorem max_error_p (b : Base t x) (g : Profile d h w z j r a) (idx : i*t^r < t^d) :
    (schedule_p b g).δ i ≤ (schedule_p b g).τ i ∧
    (schedule_p b g).τ i ≤ ((duration_p t w j:ℝ)^24)⁻¹ := by
  have stage := index_bound (fits_count_p t g).le idx
  have high := b.big
  have l := runner_big_p b g
  have p : 0 < speed_p t a := by linarith
  change gap (slots_p t d r) (speed_p t a) i ≤ cut (slots_p t d r) (speed_p t a) i ∧
    cut (slots_p t d r) (speed_p t a) i ≤ _
  constructor
  · rw [gap_exact p]
    exact mul_le_of_le_one_left (by unfold cut; positivity) ((div_le_one p).mpr (by linarith))
  have room := Nat.mul_le_mul_left (rounds_p t d r) (by omega : 25 ≤ t)
  exact cut_max (by linarith) (by unfold duration_p; positivity) (b.run_lower_p g)
    (by unfold slots_p; omega)


end Front
end BGT.Gap.Power.Rotations
