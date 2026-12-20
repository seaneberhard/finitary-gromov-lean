/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianScale
public import PowerGap.LocalProbeSelect

/-! Pay for testing every conjugacy orbit via two covers by almost commuting families. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


set_option exponentiation.threshold 25000000

theorem local_meta_bound [Nontrivial E] (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (low : j ≤ n) (gain : (3/4:ℝ)^j ≤ invPower n 2020)
    (sm : η ≤ invPower n 2591) (size : n^643 ≤ 2^j) :
    MetaCost E ((n^6130)^j) η (invPower n 120)
      ((2^(j*finrank ℝ E))^j * 2^(j*finrank ℝ E)) := by
  have a := probe_cost_scale (E := E) big dim low gain (by decide : 636+4 ≤ 990)
  have d : invPower n 636+invPower n 636 ≤ invPower n (4*120+31) := by
    rw [← two_mul]
    exact invPower_gain big (by decide) (by norm_num)
  intro I fi s R D
  refine a.to_meta (I := I) (s := s) (R := R) (D := D) (abel_cost_bound (k := 640) big dim sm size)
    (abel_cost_bound (l := j) big dim d ?_) (by positivity)
  exact (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 120+3 ≤ 643)).trans size

omit [DecidableEq (Rot E)] in
theorem local_last_bound (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (size : n^643 ≤ 2^j) :
    AbelCost E (invPower n 116) (invPower n 5) (2^(j*finrank ℝ E)) :=
  abel_cost_bound big dim (invPower_mono big (by decide))
    ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 5+3 ≤ 643)).trans size)

end Sketch
end BGT.Gap.Power.Rotations
