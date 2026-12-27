/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTighten

/-! The remaining precision allows a second capture with a smaller accuracy parameter. -/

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


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


def wideTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  testScale t ^ 100 * tightTime t k η i

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem wide_budget (big : 120000000 ≤ t) (h : 0 ≤ rankTime t k η i) :
    rankStep t * rankTime t k η i ≤ tightTime t k η i ∧
    tightTime t k η i ≤ wideTime t k η i ∧
    wideTime t k η i ≤ 9*(testScale t ^ 30 * wideTime t k η i) ∧
    9*(testScale t ^ 30 * wideTime t k η i) ≤ rankTime t k η (i+1) := by
  have m := (rank_width big).1
  have b : 6000001 ≤ t := by omega
  have a : 80000 ≤ testScale t := tower_big b _ (by decide)
  have mp : 1 ≤ rankStep t := by linarith
  have ap : 1 ≤ testScale t := by linarith
  have p : 0 ≤ tightTime t k η i := by unfold tightTime; positivity
  have q : 0 ≤ wideTime t k η i := by unfold wideTime; positivity
  refine ⟨?_,le_mul_of_one_le_left p (one_le_pow₀ ap),?_,?_⟩
  · unfold tightTime
    linarith only [show 0 ≤ rankStep t * rankTime t k η i by positivity,
      le_mul_of_one_le_left (show 0 ≤ rankStep t * rankTime t k η i by positivity)
        (one_le_pow₀ mp (n:=30))]
  · linarith only [q,le_mul_of_one_le_left q (one_le_pow₀ ap (n:=30))]
  have f : 81 * testScale t ^ 130 ≤ rankStep t :=
    (mul_le_mul_of_nonneg_right (by linarith : 81 ≤ testScale t) (by positivity)).trans
      ((pow_succ' _ _).symm.le.trans (tower_raise b (by decide) (by omega)))
  have eq : rankTime t k η (i+1) = rankStep t ^ 32 * rankTime t k η i := by
    unfold rankTime
    rw [pow_succ _ i]
    ring
  rw [eq,wideTime,tightTime]
  linarith only [mul_le_mul_of_nonneg_right f
    (show 0 ≤ rankStep t ^ 31 * rankTime t k η i by positivity)]

end Front
end BGT.Gap.Power.Rotations
