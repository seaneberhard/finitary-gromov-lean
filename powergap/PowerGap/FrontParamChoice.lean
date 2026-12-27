/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontParamRatio

/-! Selection at any profile, with no lower bound on the input dimension. -/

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

variable [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
    {G : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

theorem Case.choose_block_p (prior : Prior Q w z) (g : Profile d h w z j r a) (b : Base t x)
    (floor : Q ≤ t) (v : Case G W (2^(t^(h-1))) (t^d) l c)
    (cost : t^(d+h) ≤ l) :
    Hit (schedule_p b g) (t^(j*3000000)) (t^(h-100)) (duration_p t w j) G.attach (fun i => (i:Rot E)) := by
  have s := b.span_p g
  have len := use_length_p b g
  have base : duration_p t w j ≤ 2^(t^(h-1)) :=
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans len)
  have cap (i : ℕ) (hi : i*t^r < t^d) :=
    paid_margin_p b g hi
  exact (build_grid_p prior g b floor).direct v s.time_fit.1 len
    (lt_of_lt_of_le (by have := b.pos; positivity) cost) (Nat.pow_le_pow_right b.pos g.size.le)
    (fits_count_p t g).le _ (by exact_mod_cast s.casts.2.2.2.1) cap s.other.1
    (freeze_fit s.casts.2.2.2.1 (by exact_mod_cast base)) s.other.2
    s.casts.2.2.2.2 s.comparison (b.total_part_p g) ((b.loss_p g).trans cost)


end Front
end BGT.Gap.Power.Rotations
