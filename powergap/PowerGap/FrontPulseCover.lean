/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPulseSpan

/-! The original long cover controls products of conjugate differences. -/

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


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}


theorem FieldDesign.atom (m : FieldDesign t p D T J K Q law η) (one : 1 ∈ D)
    {a : Mark E} (h : a ∈ law.atoms) : a.2 ∈ D^reachField η (tower t 22830000) := by
  obtain ⟨q,short,le⟩ := m.short
  obtain ⟨k,w⟩ := mem_marks.mp (short h)
  exact pow_subset_pow_right one (k.trans le) w

theorem FieldData.pulse_pack (z : FieldData t p s B J K η) :
    SmallPacking ((relatives s B)^(3*(16^(t^10+1)*reachLong t η)))
      (t^101000000) 2 (10*(tower t 22830000)⁻¹) := by
  intro S sub apart
  rw [← pow_mul] at sub
  obtain ⟨C,size,c⟩ := z.cover
  have cover (X) (h : X ∈ S) := c X
    (pow_subset_pow_right (rel_one z.ne) (pulse_span z.big) (sub h))
  choose! f m r using cover
  have e : S.card ≤ C.card := by
    refine card_le_card_of_injOn f (fun a ha => m a ha) ?_
    intro U hU V hV eq
    by_contra ne
    have d := norm_sub_le_norm_sub_add_norm_sub (op U) (f U) (op V)
    rw [norm_sub_rev (f U) (op V),eq] at d
    have g := r U hU
    rw [eq] at g
    exact (apart U hU V hV ne).not_ge (d.trans (by linarith only [g,r V hV]))
  have b := z.big
  exact (e.trans size).trans_lt (Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by omega) (by decide)))

end Front
end BGT.Gap.Power.Rotations
