/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StepDefect

/-! Mix the squared displacement of a letter that almost fixes the exceptional space. -/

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

omit [DecidableEq (Rot E)] in
theorem step_mean (law : Law E) (B : E →L[ℝ] E) (p : ‖B‖ ≤ 1)
    (small : ‖frame (P.starProjection*C)‖^2 ≤ δ^2) :
    law.mean (fun U => ‖frame (B*op U*C)‖^2) ≤
      2*law.mean (fun U => ‖frame (B*op U*(Pᗮ.starProjection*C))‖^2)+2*δ^2 := by
  rw [← expect_scale,← law.mean_const (2*δ^2),← Law.mean_add]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (step_discard _ p i.2 small) (law.pos _ hi)

omit [DecidableEq (Rot E)] in
theorem step_law [Nontrivial E] (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (sym : Reversible law) (u : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (b : ‖B‖ ≤ 1) (small : ‖frame ((forbidden J K Q).starProjection*C)‖^2 ≤ r^2)
    (size : ‖frame C‖^2 ≤ r) (dust : dR E*(tower t 1164810)⁻¹ ≤ r) :
    law.mean (fun U => ‖frame (B*op U*C)‖^2) ≤ 4*r*‖frame B‖^2+4*r^2 := by
  let P := forbidden J K Q
  have l := ray_operator (C := Pᗮ.starProjection*C) big h u dim b
    (fun x => Pᗮ.starProjection_apply_mem (C x))
  rw [sym (fun U => ‖frame (B*op U*(Pᗮ.starProjection*C))‖^2)] at l
  have a := (ray_frame_left Pᗮ.starProjection_norm_le C).trans size
  have e := mul_le_mul a (add_le_add (le_refl (2*‖frame B‖^2)) dust)
    (add_nonneg (by positivity) (mul_nonneg (dR_nonneg _) (inv_pos.mpr (tower_pos _ _)).le))
    ((sq_nonneg _).trans size)
  refine (step_mean law _ b small).trans ?_
  change 2*law.mean (fun U => ‖frame (B*op U*(Pᗮ.starProjection*C))‖^2)+_ ≤ _
  linarith only [l.trans e]

variable [Finite I]

theorem step_good (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (h : ∀ v ∈ forbidden J K Q, ‖X v-v‖ ≤ r*‖v‖)
    (size : ‖vector X‖^2 ≤ r) (dust : dR E*(tower t 1164810)⁻¹ ≤ r) : StepMix law r X := by
  let := Ready.nontrivial p
  intro Y
  have g : ‖frame (op X⁻¹-1)‖^2 ≤ r := by
    rw [frame_square,defect_right,defect_inv,defect_trace]
    exact size
  have m := step_law big d.moments d.sym p.units (ray_capacity p d)
    (step_bound Y) (step_input h ((sq_nonneg _).trans size)) g dust
  simp only [smul_mul_assoc,step_half,← vector_eq] at m
  rw [expect_scale] at m
  simp only [step_identity]
  linarith only [m]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
