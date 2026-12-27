/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontArray

/-! The displacement tests fit below a single step of the outer clock. -/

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


theorem Selected.time_cost (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    0 ≤ rankTime t k η i ∧
    pairScale t * rankTime t k η i ≤ (testScale t)^4 * rankTime t k η i ∧
    (testScale t)^4 * rankTime t k η i ≤ tightTime t k η i ∧
    tightTime t k η i ≤ passTime t k η i ∧
    passTime t k η i ≤ clockAt t η (k+1) := by
  obtain ⟨n,h,_,_⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  obtain ⟨l,_,m,r⟩ := wide_budget z.big n
  obtain ⟨a,_,hi,_⟩ := z.test_room
  obtain ⟨p,_,f⟩ := pair_room z.big
  have x : 1 ≤ testScale t := by linarith
  have y : 1 ≤ pairScale t := by linarith
  have id := n.trans (h.trans l)
  refine ⟨n,mul_le_mul_of_nonneg_right ?_ n,?_,le_mul_of_one_le_left id (one_le_pow₀ x),?_⟩
  · exact (le_self_pow₀ y (by decide : 11 ≠ (0:ℕ))).trans
      (f.trans (le_self_pow₀ x (by decide)))
  · exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ x
      (by decide : 4 ≤ (12:ℕ))).trans hi) n).trans l
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ x
    (by decide : 60 ≤ (100:ℕ))) id).trans (m.trans (r.trans
      (rank_range z.big z.room.2.1.le (Nat.succ_le_of_lt d.step)).2))

end Front
end BGT.Gap.Power.Rotations
