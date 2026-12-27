/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontOrientScale

/-! Time available after reserving a fixed number of powers of the scalar mesh. -/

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


def clockAt (t : ℕ) (η : ℝ) (k : ℕ) := η*(tower t 22830000)^k

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem clock_add : clockAt t η (k+l) = clockAt t η k*(tower t 22830000)^l := by
  rw [clockAt,clockAt,pow_add,mul_assoc]

theorem FieldData.later (z : FieldData t p s B J K η) (stop : k ≤ t) :
    (tower t 27187998)⁻¹ ≤ clockAt t η k ∧
    clockAt t η k ≤ η*tower t 22840000 ∧ clockAt t η k ≤ ((p:ℝ)^24)⁻¹ ∧
    clockAt t η k ≤ 1 := by
  have hi := z.big
  have m := z.room.2.1.le
  have a : clockAt t η k ≤ η*tower t 22840000 :=
    mul_le_mul_of_nonneg_left (tower_raise (by omega) (by decide) stop) m
  have b := a.trans z.small
  exact ⟨z.low.trans (le_mul_of_one_le_right m (one_le_pow₀ (tower_one _ _))),
    a,b,b.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ((tower_one _ _).trans z.large)))⟩

theorem FieldData.positive (z : FieldData t p s B J K η) (k : ℕ) :
    0 < clockAt t η k := mul_pos z.room.2.1 (pow_pos (tower_pos _ _) _)

theorem FieldData.orient (z : FieldData t p s B J K η) (D : Finset (Rot E))
    (stop : k+4 ≤ t) :
    ∃ (law : Law E) (q : ℕ), law.Short D q ∧
      (q:ℝ)*clockAt t η k ≤ (tower t 22830000)⁻¹ ∧
      ∀ P : Submodule ℝ E, Fixed D id (law.mean (tilted P)) (clockAt t η (k+5)) := by
  have hi := z.big
  have l := (z.later stop).2.2.2
  rw [clock_add] at l ⊢
  have m := z.later (by omega : k ≤ t)
  exact orient_law D (tower_big (by omega) _ (by decide)) (z.positive k)
    (orient_count z.big z.dim) l (orient_box z.big m.1 m.2.2.2)


end Front
end BGT.Gap.Power.Rotations
