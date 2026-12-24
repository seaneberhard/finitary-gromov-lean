/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WindowPayments
public import PowerGap.OpeningCuts
public import PowerGap.ThinImages
public import PowerGap.OpeningWindow
public import PowerGap.OpeningScores
public import PowerGap.ArcWindow
public import PowerGap.ArcFibres
public import PowerGap.ArcSample

/-! Use a phase-labelled mesh already in the opening window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem opening_edge (e : ℕ) : 2*openIndex e ≤ min 510030 (max 2016 (e-2234500+30)) := by
  unfold openIndex
  omega

theorem opening_mesh_fit (lo : 1512395 ≤ e) :
    (Rotations.splitAt e+25)+(openIndex e+2)+(openIndex e+2) < e := by
  have r : 2*Rotations.splitAt e ≤ e+1511504 := by rw [splitAt_eq]; omega
  have h : Rotations.splitAt e+2046 ≤ e := by rw [splitAt_eq]; omega
  unfold openIndex
  omega

end Sketch
end BGT.Gap.Power.Rotations
