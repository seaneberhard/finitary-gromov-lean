/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramFront
public import PowerGap.GramBessel

/-! Moving two selected indices to the columns after contraction against a projected pair. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

def clipped (q : Finset D) (M : D → D → ℝ) (a b : D) :=
  gate q a * gate q b * M a b

def shorten (hi : i ∈ s) (hj : j ∈ s.erase i) (M : D → D → ℝ)
    (T : (s → D) → A → ℝ) (x : ↥((s.erase i).erase j) → D) (z : A) :=
  ∑ a, ∑ b, M a b*T ((twoFront D hi hj).symm ((a,b),x)) z

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem two_layout (hi : i ∈ s) (hj : j ∈ s.erase i)
    (T : (I → D) → ℝ) (x : ↥((s.erase i).erase j) → D)
    (a b : D) (z : Vacant s → D) :
    layout s T ((twoFront D hi hj).symm ((a,b),x)) z =
      layout ((s.erase i).erase j) T x ((twoBack D hi hj).symm ((b,a),z)) := by
  change layout s T ((peel D hi).symm (a,(peel D hj).symm (b,x))) z = _
  rw [move_layout hi,(peel D hi).apply_symm_apply]
  change layout (s.erase i) T ((peel D hj).symm (b,x)) ((back D hi).symm (a,z)) = _
  rw [move_layout hj,(peel D hj).apply_symm_apply]
  rfl

omit [Fintype I] [Fintype D] in
theorem mask_two (hi : i ∈ s) (hj : j ∈ s.erase i)
    (q : Finset D) (x : ↥((s.erase i).erase j) → D)
    (a b : D) :
    mask q ((twoFront D hi hj).symm ((a,b),x)) =
      gate q a * (gate q b * mask q x) := by
  change mask q ((peel D hi).symm (a,(peel D hj).symm (b,x))) = _
  rw [mask_peel hi,(peel D hi).apply_symm_apply]
  change gate q a * mask q ((peel D hj).symm (b,x)) = _
  rw [mask_peel hj,(peel D hj).apply_symm_apply]

omit [Fintype I] in
theorem cut_shorten (hi : i ∈ s) (hj : j ∈ s.erase i)
    (q : Finset D) (T : (I → D) → ℝ) (M : D → D → ℝ)
    (x : ↥((s.erase i).erase j) → D) (a b : D) (z : Vacant s → D) :
    table q ((s.erase i).erase j) (compress (clipped q M) i j T) x
      ((twoBack D hi hj).symm ((b,a),z)) =
      shorten hi hj M (table q s T) x z / Fintype.card D := by
  rw [table,← two_layout hi hj]
  simp only [layout,compress,LinearMap.coe_mk,AddHom.coe_mk,traceAt,
    front_layout hi hj,(twoFront D hi hj).apply_symm_apply,
    clipped,shorten,table,mask_two hi hj,← mul_div_assoc,mul_sum]
  refine congrArg (fun t : ℝ => t / Fintype.card D) (sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => ?_)
  ring

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
