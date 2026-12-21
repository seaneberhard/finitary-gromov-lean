/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceSmoothing
public import PowerGap.SlicePlaneCut

/-! Cutting the averaged operator gives a common plane of small codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}
variable [DecidableEq (Rot E)] {S D : Finset (Rot E)} {m : ℕ}

set_option maxHeartbeats 80000 in
theorem scalar_plane (a : ScalarList J K)
    (dim : finrank ℝ Q + finrank ℝ Q < finrank ℝ E)
    (fee : finrank ℝ Q ≤ 10*s) (p : 0 ≤ w) (z : 3*w ≤ δ)
    (c : ∀ j ≤ m, ∀ U ∈ D^j, Commute J (op U))
    (fit : ∀ j ≤ m, ∀ U ∈ D^j, ∀ V ∈ S,
      ∃ u, SliceNorm Qᗮ (op (U⁻¹*V*U)-scaleMatrix J u) w)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (pos : 0 < g) (small : g ≤ 1) (low : (finrank ℝ E:ℝ)*g ≤ 1/4)
    (cut : cutError (finrank ℝ E) g δ ≤ ε) (scale : δ*g⁻¹*g⁻¹ ≤ ε) :
    ∃ P : Submodule ℝ E, ScalarPlane D S J P s ε := by
  obtain ⟨A,b,f,w,t⟩ := joint_scalar (s := s) (Q := Q) (D := D) (S := S)
    (m := m) (w := w) (δ := δ) a dim fee p z c fit many
  exact cut_joint (s := s) (J := J) (D := D) (S := S) (δ := δ) (ε := ε) (A := A) (g := g)
    b f w t pos small low cut scale

end Sketch
end BGT.Gap.Power.Rotations
