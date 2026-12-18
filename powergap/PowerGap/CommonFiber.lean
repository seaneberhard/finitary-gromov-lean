/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JointSeparation
public import PowerGap.CommutantCount

/-! Rebase a small cell at one of its own conjugators and use both restrictions on differences. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

variable [Nontrivial E] [DecidableEq (Rot E)]
  {a b c : Finset (Rot E)} {u : ℝ} {m : ℕ}

theorem refine_joint (units : ScalarList J K) (ap : Apart a δ) (length : 0 < L)
    (sn : 0 < s) (fit : 1+s ≤ 2^l*s) (low : 64*dR E^2*s ≤ δ)
    (p : 0 ≤ r) (small : 8*dR E^2*(2*r) ≤ 1) (radius : √(dR E)*u ≤ r)
    (near : ∀ X ∈ a, separation X U ≤ u)
    (pair : ∀ X ∈ a, ∀ Y ∈ a, X ≠ Y → separation X Y ≤ 2*u →
      OnPairs J K Q (offset (X⁻¹*Y)) (r*‖offset (X⁻¹*Y)‖))
    (cut : ‖edges (forbidden J K Q) * adAverage W L * Hᗮ.starProjection‖ ≤ 1/2)
    (room : 8*((L:ℝ)*ε) ≤ δ) (orbit : ∀ V ∈ a, separation (turn W U) (turn W V) ≤ ε) :
    a.card ≤ 2^(l*(finrank ℝ H+4*finrank ℝ E)) := by
  let f := fun V => U⁻¹*V
  have eq : (a.image f).card = a.card :=
    card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel e)
  rw [← eq]
  apply joint_card units (by positivity : 0 ≤ 2*r) sn small low room
    (adAverage_bound W L) cut fit
  · intro Y y
    obtain ⟨V,v,rfl⟩ := mem_image.mp y
    exact ad_motion length ((turn_relative U V W).le.trans (orbit V v))
  · intro Y y Z z ne
    obtain ⟨V,v,rfl⟩ := mem_image.mp y
    obtain ⟨T,t,rfl⟩ := mem_image.mp z
    have mov : ‖offset (f T)‖ ≤ r := by
      rw [show f T=U⁻¹*T from rfl,relative_norm]
      exact (op_le_separation T U).trans
        ((mul_le_mul_of_nonneg_left (near _ t) (sqrt_nonneg _)).trans radius)
    have rel : (f T)⁻¹*f V = T⁻¹*V := by unfold f; group
    apply OnPairs.unbase _ mov
    rw [rel]
    apply pair _ t _ v (fun e => ne (congrArg f e.symm))
    rw [two_mul]
    exact (separation_tri T U V).trans (add_le_add (near _ t)
      ((separation_symm _ _).le.trans (near _ v)))
  intro Y y Z z ne
  obtain ⟨V,v,rfl⟩ := mem_image.mp y
  obtain ⟨T,t,rfl⟩ := mem_image.mp z
  unfold f
  rw [separation_left]
  exact ap V v T t (fun e => ne (congrArg f e))

end Sketch
end BGT.Gap.Power.Rotations
