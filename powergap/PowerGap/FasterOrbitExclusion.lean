/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DensityRescale
public import PowerGap.SuccinctOrbitExclusion
public import PowerGap.FasterTwoAscents
public import PowerGap.PilotPrelude

/-! Use successive disjoint intervals of word lengths. Each is long enough to pay for its own net entirely from the covering hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Faster
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem no_design (t : ℕ) : ¬ DesignBlock t := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_,_,_,d⟩
  exact two_ascents p d (w := 487648) (by decide) (by decide) (by decide)

theorem uniform_packing {T u m : ℕ} (scale : divisorBase ≤ T) (le : T ≤ u)
    (dim : m ≤ T^2999941) :
    CoveredProducts (2^(T^935500)) m (2^(u^5109949)) (u^5110004) := by
  refine rank_scale dim (divisorBase_start.trans scale) le ?_
    (no_ready (divisorBase_start.trans (scale.trans le)) (scale.trans le)
      (fun r => no_design u (design_block r)))
  intro f sm low V _ _ _ _ W Z
  have ha : 24 ≤ Succinct.Sketch.primeCutoff := by
    rw [Succinct.Sketch.primeCutoff_eq]
    exact (by decide : 24 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hb : 4*Succinct.Sketch.primeCutoff ≤ primeCutoff := by
    rw [Succinct.Sketch.primeCutoff_eq,primeCutoff_eq]
    refine (Nat.mul_le_mul_right _ (by decide : (4:ℕ) ≤ 2^2)).trans ?_
    rw [← pow_add]
  have start : 2*5123004+1 ≤ Succinct.Sketch.divisorBase ∧ Succinct.Sketch.divisorBase^2 ≤ divisorBase := by
    rw [Succinct.Sketch.divisorBase_eq,divisorBase_eq]
    exact density_threshold ha hb (by decide)
  refine density_rescale (F:=935500) (A:=5109949) (C:=5110004)
    (G:=922000) (B:=5122946) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) start.1 (start.2.trans scale) le (sm.trans dim) low ?_ W Z
  intro v hv x hx U _ _ _ _ X Y
  exact Succinct.Sketch.uniform_packing hv hx le_rfl X Y

end Sketch
end BGT.Gap.Power.Rotations.Faster
end
