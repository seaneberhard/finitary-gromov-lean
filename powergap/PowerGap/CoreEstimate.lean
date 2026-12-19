/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreWords
public import PowerGap.CoreAverage
public import PowerGap.CoreSides

/-! All products have small Hilbert–Schmidt displacement. Midpoint descent then gives one common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)]

structure CoreBudget (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ε η δ : ℝ) (H m r : ℕ) : Prop where
  powers : 0 < H
  steps : 0 < m
  nn : 0 ≤ ε
  tiny : ε ≤ 1/100
  few : 3000*(dR E*ε^2) ≤ r
  scale : 0 ≤ η
  room : 8/H ≤ η^2
  dim : 4*r < finrank ℝ E
  walk : (finrank ℝ E:ℝ) * (5*m*η)^2 ≤ r
  tol : 0 ≤ δ
  many : 4*(finrank ℝ E:ℝ) < m*δ^2

theorem CoreAccess.common (p : CoreAccess D J H m C) (s : ScalarList J K) (b : Early D J ε θ)
    (z : CoreBudget E ε η δ H m r)
    (base : ∀ V ∈ C, 1/100 < bias J V ∧ NearOn V 1 (r+r) (3*η)) :
    ∃ (A : E →L[ℝ] E) (P : Submodule ℝ E), finrank ℝ P ≤ 160*r ∧
      ‖(A-1)*Pᗮ.starProjection‖ ≤ 1/4 ∧ ∀ V ∈ C, ‖(op V-1)*A‖ ≤ δ := by
  have short (k : ℕ) (hk : k ≤ m) (V : Rot E) (hv : V ∈ C^k) :
      ‖vec (op V-1)‖^2 ≤ 10*r := by
    have nw := (p.words s b z.powers z.nn z.tiny z.few z.scale z.room z.dim base hk hv).2
    have pn := z.scale
    apply (nw.energy (by positivity)).trans
    have w : (finrank ℝ E:ℝ)*(5*k*η)^2 ≤ r := by
      refine le_trans ?_ z.walk
      gcongr
    linarith only [w]
  obtain ⟨A,c,f⟩ := core_average z.tol z.many short
  obtain ⟨P,o,w⟩ := core_cut c
  exact ⟨A,P,o,w,f⟩

end Sketch
end BGT.Gap.Power.Rotations
