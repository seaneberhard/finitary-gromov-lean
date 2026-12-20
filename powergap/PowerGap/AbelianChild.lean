/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianPrice
public import PowerGap.SplitMetric

/-! Compression and orthogonalization of a whole family on either side of a split. -/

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

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}

variable {I : Type} {s : Finset I} {Y : I → Rot E} {σ : ℝ}

theorem NearComm.child (c : NearComm s Y ε) (p : 0 ≤ τ) (small : τ < 1)
    (h : ∀ i ∈ s, SmallCross P (Y i) τ) :
    ∃ Z : I → Rot P, NearComm s Z (ε+6*τ^2) ∧ Follows s Y 1 P Z (2*τ) := by
  have k (i : I) : ∃ V : Rot P, i ∈ s → ‖op V-cornerMap P P (Y i)‖ ≤ τ^2 := by
    by_cases hi : i ∈ s
    · obtain ⟨V,a⟩ := (h i hi).polar_part p small
      exact ⟨V,fun _ => a⟩
    exact ⟨1,fun n => False.elim (hi n)⟩
  choose Z z using k
  refine ⟨Z,fun i hi j hj => ?_,fun i hi v => ?_⟩
  · exact (h i hi).corner_comm (h j hj) p (z i hi) (z j hj) (c i hi j hj)
  exact (h i hi).follows p small (z i hi) v

end Sketch
end BGT.Gap.Power.Rotations
