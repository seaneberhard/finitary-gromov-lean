/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOrderInvariant

/-! The averaging law is supported on words within the length budget of the cover. -/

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



variable {a : ℝ}

theorem law_span (big : 80000 ≤ a) (dp : 0 < δ) (size : (n:ℝ) ≤ a)
    (bound : (j:ℝ)*(δ*a^4) ≤ 2) : j*n ≤ reachField δ a := by
  have p : 0 < a := by linarith only [big]
  apply Nat.le_floor
  rw [Nat.cast_mul,← one_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ p
  calc
    _ ≤ j*a*(δ*a^2)*a := by gcongr
    _ = j*(δ*a^4) := by ring
    _ ≤ 2 := bound
    _ ≤ 1*a := by linarith only [big]

theorem FieldData.short_comparison (z : FieldData t p s B J K η) (D : Finset (Rot E)) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧ q ≤ reachField η (tower t 22830000) ∧
      law.Compares D η (clockAt t η 4) (clockAt t η 4) := by
  have l := z.big
  have big := tower_big (by omega : 6000001 ≤ t) 22830000 (by decide)
  have dp := z.room.2.1
  have ep := z.positive 4
  have sm := (z.later (by omega : 4 ≤ t)).2.2.2
  have tiny : η ≤ 1 := by simpa [clockAt] using (z.later (by omega : 0 ≤ t)).2.2.2
  obtain ⟨j,lo,hi⟩ := turn_integer ep sm
  obtain ⟨law,w,fix⟩ := short_law (a:=0) D ep dp (orient_box z.big z.low tiny) lo le_rfl
  rw [pow_zero,inv_one,mul_one] at fix
  exact ⟨law,_,w,law_span big dp (orient_count z.big z.dim) hi,fix⟩

end Front
end BGT.Gap.Power.Rotations
