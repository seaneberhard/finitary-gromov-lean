/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontIterations

/-! Uniform control of the roundoff errors for every split available at this dimension. -/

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

variable {i : ℕ}

theorem cut_max (s : 1 ≤ β) (p : 0 < α) (fit : α ≤ β^J)
    (room : i+1+J*24 ≤ j+2) : cut j β i ≤ (α^24)⁻¹ := by
  have pos : 0 < β := by linarith
  rw [cut,le_inv_comm₀ (by positivity) (by positivity),inv_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le fit 24) (by positivity)).trans ?_
  rw [← pow_mul,← pow_add,add_comm (J*24)]
  exact pow_le_pow_right₀ s room

theorem runner_big (b : Base t x) : 80000 ≤ runner t :=
  tower_big (by have := b.big; omega) _ (by decide)

theorem max_error (b : Base t x) (g : Window d h w z) (idx : i*t^50900000 < t^d) :
    (schedule b g).δ i ≤ (schedule b g).τ i ∧
    (schedule b g).τ i ≤ ((duration t w:ℝ)^24)⁻¹ := by
  have stage := index_bound (fits_count t g).le idx
  have high := b.big
  have l := runner_big b
  have p : 0 < runner t := by linarith
  change gap (slots t d) (runner t) i ≤ cut (slots t d) (runner t) i ∧
    cut (slots t d) (runner t) i ≤ _
  constructor
  · rw [gap_exact p]
    exact mul_le_of_le_one_left (by unfold cut; positivity) ((div_le_one p).mpr (by linarith))
  have room := Nat.mul_le_mul_left (splitRounds t d) (by omega : 25 ≤ t)
  exact cut_max (by linarith) (by unfold duration; positivity) (b.run_lower g)
    (by unfold slots; omega)

end Front
end BGT.Gap.Power.Rotations
