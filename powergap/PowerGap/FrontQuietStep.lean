/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietBudget

/-! Every small word with a sufficiently short commutator almost commutes with the quiet set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}


theorem FieldDesign.quiet_step (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (h : Z ∈ T)
    (mem : X⁻¹*(Z⁻¹*X*Z) ∈ (relatives s B)^reachLong t η)
    (x : ‖offset X‖ ≤ invPower t 3000000001) :
    ‖op (Z⁻¹*X*Z)-op X‖ < (tower t 22724000)⁻¹ := by
  by_contra! lo
  have y : ‖offset (Z⁻¹*X*Z)‖ ≤ invPower t 3000000001 := by
    rw [offset,shift_back]
    exact (back_bound _ _).trans x
  obtain ⟨c,d⟩ := m.off_difference z mem lo x y
  have q := quiet_corner X (m.quiet Z h) (by positivity)
  have w := twist_cancel X (word_central z.left (m.words h)) (word_central z.right (m.words h))
  have a := (pulse_ranks z.big z.high.le m.rank).1
  have dp : 1 ≤ dR E := by unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have b := z.big
  have v := (invPower_pos (by omega : 6000001 ≤ t) 200000000).le
  have i := (inv_pos.mpr (tower_pos _ _)).trans_le lo
  have o := total_test z.units m.field (by omega) (by positivity) (by positivity) c d q w
  obtain ⟨u,g⟩ := quiet_budget z.big z.dim z.large lo
  exact (quiet_absorb dp v i u g).not_ge o

end Front
end BGT.Gap.Power.Rotations
