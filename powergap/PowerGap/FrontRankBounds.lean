/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRankSchedule

/-! Parameter bounds for each rank step and both types of label restrictions. -/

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


omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem rank_adjacent (a : 120000000 ≤ t) (ep : 0 ≤ η) (fit : i < t^22435000)
    (stop : k+1 ≤ t) :
    0 ≤ rankTime t k η i ∧
    rankTime t k η i ≤ rankStep t * rankTime t k η i ∧
    9*(rankStep t ^ 30*(rankStep t * rankTime t k η i)) ≤ rankTime t k η (i+1) ∧
    rankTime t k η (i+1) ≤ η*tower t 22840000 := by
  have p := (rank_width a).1
  have q : 0 ≤ rankTime t k η i := by
    unfold rankTime
    have := tower_pos t 22830000
    positivity
  refine ⟨q,le_mul_of_one_le_left q (by linarith),?_,?_⟩
  · have z := mul_le_mul_of_nonneg_right (show 9 ≤ rankStep t by linarith)
      (show 0 ≤ rankStep t ^ 30*(rankStep t * rankTime t k η i) by positivity)
    refine z.trans_eq ?_
    simp only [rankTime,pow_succ _ i]
    ring
  exact (rank_range a ep fit).2.trans
    (mul_le_mul_of_nonneg_left (tower_raise (by omega) (by decide) stop) ep)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem rank_labels (tp : 0 < t) (cap : b ≤ t^58687700) (fit : i ≤ t^22435000) :
    i*b ≤ t^81122800 :=
  (Nat.mul_le_mul fit cap).trans
    ((pow_add _ _ _).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem FieldData.room (z : FieldData t p s B J K η) :
    0 < t ∧ 0 < η ∧ 5*t^53935000 ≤ finrank ℝ E ∧ (finrank ℝ E:ℝ) ≤ rankStep t := by
  have a := z.big
  have b : 0 < t := by omega
  refine ⟨b,(inv_pos.mpr (tower_pos _ _)).trans_le z.low,?_,
    (Nat.cast_le.mpr z.dim).trans (rank_width a).2.1⟩
  exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ t)).trans
    ((pow_succ' _ _).symm.le.trans ((Nat.pow_le_pow_right b (by decide)).trans z.high.le))


end Front
end BGT.Gap.Power.Rotations
