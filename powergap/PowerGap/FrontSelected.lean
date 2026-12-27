/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontScales

/-! The numerical selection statement for a single separated-cover case. -/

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

theorem margins (b : Base t x) (g : Window d h w z) (idx : i*t^50900000 < t^d) :
    (tower t (h-2))⁻¹ ≤ (schedule b g).δ i ∧
    tower t 16999999 * (schedule b g).δ i ≤ (schedule b g).τ i ∧
    (schedule b g).τ i ≤ ((duration t w:ℝ)^24)⁻¹ := by
  have high := runner_big b
  have pos : 0 < runner t := by linarith
  have one := one_le_pow₀ (show 1 ≤ runner t by linarith) (n:=i)
  refine ⟨?_,?_,(max_error b g idx).2⟩
  · change _ ≤ gap (slots t d) (runner t) i
    refine ((inv_le_inv₀ (tower_pos _ _) (by positivity)).mpr (run_limit b g)).trans ?_
    rw [gap,← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [one]) (by positivity)
  change tower t 16999999 * gap (slots t d) (runner t) i ≤ cut (slots t d) (runner t) i
  rw [gap,cut,← mul_div_assoc,← mul_assoc,mul_comm _ 3,pow_succ' (runner t) i]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (runner_ratio b)
    (by positivity)) (by positivity)

variable [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
    {G : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

theorem Case.select (prior : Prior Q w z) (g : Window d h w z) (b : Base t x)
    (floor : Q ≤ t) (v : Case G W (2^(t^(h-1))) (t^d) l c)
    (large : t^51000000 < finrank ℝ E) (cost : t^(d+h) ≤ l) :
    Success (schedule b g) (t^51000000) (t^(h-100)) G.attach (fun i => (i:Rot E)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  have s := b.span g
  have len := use_length b g
  have base : duration t w ≤ 2^(t^(h-1)) :=
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans len)
  have cap (i : ℕ) (hi : i*t^50900000 < t^d) :=
    (max_error b g hi).1.trans (max_error b g hi).2
  exact (build_grid prior g b floor).find v s.time_fit.1 len
    ((Nat.pow_le_pow_right b.pos (by decide : 50900000 ≤ (51000000:ℕ))).trans large.le)
    (fits_count t g).le _ cap s.other.1
    (freeze_fit s.casts.2.2.2.1 (by exact_mod_cast base)) s.other.2 ((b.loss g).trans cost)

end Front
end BGT.Gap.Power.Rotations
