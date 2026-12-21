/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceOrbit

/-! Smoothing simultaneously for the scalar errors and the generators. -/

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

theorem joint_scalar (a : ScalarList J K)
    (dim : finrank ℝ Q + finrank ℝ Q < finrank ℝ E)
    (fee : finrank ℝ Q ≤ 10*s) (p : 0 ≤ w) (z : 3*w ≤ δ)
    (c : ∀ j ≤ m, ∀ U ∈ D^j, Commute J (op U))
    (fit : ∀ j ≤ m, ∀ U ∈ D^j, ∀ V ∈ S,
      ∃ u, SliceNorm Qᗮ (op (U⁻¹*V*U)-scaleMatrix J u) w)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ 10*s ∧
      (∀ V ∈ S, ∃ u, ‖(op V-scaleMatrix J u)*A‖ ≤ δ) ∧
      ∀ U ∈ D, commError A U ≤ δ := by
  let T : Set (E →L[ℝ] E) := {M | ∃ V ∈ S, ∃ u : ℂ,
    M = op V-scaleMatrix J u ∧ SliceNorm Qᗮ M w}
  have t : ActiveFamily T D m δ Qᗮ.starProjection := by
    rintro j l U k M ⟨V,v,u,rfl,f⟩
    obtain ⟨x,y⟩ := fit j l U k V v
    exact (rotated_restriction f a dim p (c j l U k) y).trans z
  have h : ‖vec (Qᗮ.starProjection-1)‖^2 ≤ 10*s :=
    (good_displacement Q).trans (by exact_mod_cast fee)
  obtain ⟨A,b,d,y,e⟩ := t.smooth (le_trans (by positivity) z) many
    Qᗮ.starProjection_norm_le h
  refine ⟨A,b,d,?_,e⟩
  intro V v
  obtain ⟨u,f⟩ := fit 0 (Nat.zero_le _) 1 (by simp) V v
  simp only [inv_one,one_mul,mul_one] at f
  exact ⟨u,y _ ⟨V,v,u,rfl,f⟩⟩

end Sketch
end BGT.Gap.Power.Rotations
