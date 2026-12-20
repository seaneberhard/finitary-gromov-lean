/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LinearMixing

/-! For signed mixing only a single squared displacement is tested at a time. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]

def StepMix (law : Law E) (r : ℝ) (X : Rot E) :=
  ∀ Y : Rot E, law.mean (fun U => tau (defect Y*spun (defect X) U)) ≤
    4*r*‖vector Y‖^2+16*r^2

theorem Mixes.step (h : Mixes law r) (size : ‖vector X‖^2 ≤ 4*r) : StepMix law r X := by
  intro Y
  have a := h _ _ (defect_bound Y) (defect_bound X) (defect_symm X)
  rw [defect_trace,defect_trace] at a
  exact a.trans (by linarith only [mul_le_mul_of_nonneg_left size (sq_nonneg ‖vector Y‖)])

theorem StepMix.cross (h : StepMix law r X) (U : Rot E) :
    (lawPool law).avg (fun a =>
      ⟪frame (spun (defect X) U),frame (spun (defect X) a.2)⟫) ≤
        4*r*‖vector X‖^2+16*r^2 := by
  have a := h (U*X*U⁻¹)
  rw [← defect_trace,defect_action,spun_tau,defect_trace] at a
  simp only [frame_inner,spun_symm (defect_symm X)]
  exact a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
