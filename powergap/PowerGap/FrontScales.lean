/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReach

/-! The last admissible split is still accurate for the entire smaller packing theorem. -/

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

theorem use_length (b : Base t x) (g : Window d h w z) :
    (duration t w)^4*2 ≤ (2:ℕ)^(t^(h-1)) := by
  have u := b.big
  have m := g.room
  have a : 1 ≤ t^(17*w+1) := Nat.one_le_iff_ne_zero.mpr (by have := b.pos; positivity)
  unfold duration
  rw [← pow_mul,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  exact (show t^(17*w+1)*4+1 ≤ t^(17*w+1)*5 by omega).trans
    ((Nat.mul_le_mul_left _ (by omega : 5 ≤ t)).trans
      ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right b.pos (by omega))))

theorem run_limit (b : Base t x) (g : Window d h w z) :
    (runner t)^(slots t d+2) ≤ tower t (h-2) := by
  have high := b.big
  have m := g.split
  have ht := b.pos
  have len : slots t d+2 ≤ t^(d-50900000+2) := by
    unfold slots splitRounds
    rw [← pow_succ,show d-50900000+2=d-50900000+1+1 by omega,pow_succ t (d-50900000+1)]
    have u : 1 ≤ t^(d-50900000+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact (show t^(d-50900000+1)+2 ≤ t^(d-50900000+1)*3 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  unfold runner tower
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  exact (Nat.mul_le_mul_left _ len).trans
    ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right ht (by omega)))

theorem runner_ratio (b : Base t x) : 3*tower t 16999999 ≤ runner t := by
  have h := b.big
  have s : 3 ≤ tower t 16999999 :=
    le_trans (by norm_num : (3:ℝ) ≤ 80000) (tower_big (by omega) _ (by decide))
  unfold runner
  exact (mul_le_mul_of_nonneg_right s (tower_pos _ _).le).trans ((sq _).symm.le.trans
    (tower_raise (by omega) (by decide) (by omega)))

end Front
end BGT.Gap.Power.Rotations
