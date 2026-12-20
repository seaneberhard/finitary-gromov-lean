/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Adjust
public import PowerGap.Polar

/-! Orthogonal restrictions on an almost invariant plane. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

theorem plane_polar (low : commError P.starProjection U ≤ ε) (small : ε < 1) :
    ∃ V : Rot P, Shadows P.subtypeₗᵢ U V (2*ε) := by
  have nn := (commError_nonneg _ _).trans low
  let M := compress P (op U)
  have b := (compress_le P _).trans (norm_op U)
  have a (v : P) : (1-ε)*‖v‖ ≤ ‖M v‖ := by
    have h := (norm_sub_norm_le (U (v:E)) (M v : E)).trans (compressed_action low v)
    rw [U.norm_map] at h
    change ‖v‖ - ‖M v‖ ≤ ε * ‖v‖ at h
    linarith only [h]
  obtain ⟨V,w⟩ := polar M nn small b a
  refine ⟨V,fun x => ?_⟩
  have h := ((op V-M).le_opNorm x).trans (mul_le_mul_of_nonneg_right w (norm_nonneg x))
  rw [sub_apply,op_apply,norm_sub_rev] at h
  have q := norm_sub_le_norm_sub_add_norm_sub (U (x:E)) (M x : E) (V x : E)
  change ‖U (x:E) - (V x : E)‖ ≤ _
  rw [two_mul,add_mul]
  exact q.trans (add_le_add (compressed_action low x) h)

omit [FiniteDimensional ℝ E] in
theorem shadows_relax {X : Rot P} (a : Shadows P.subtypeₗᵢ U X ε) (le : ε ≤ δ) :
    Shadows P.subtypeₗᵢ U X δ :=
  fun x => (a x).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
theorem shadows_update {X Y : Rot P} (a : Shadows P.subtypeₗᵢ U X ε)
    (b : ‖op X-op Y‖ ≤ δ) : Shadows P.subtypeₗᵢ U Y (ε+δ) := by
  intro v
  have h := ((op X-op Y).le_opNorm v).trans (mul_le_mul_of_nonneg_right b (norm_nonneg v))
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.subtypeₗᵢ (X v)) _).trans
    (add_le_add (a v) ?_)
  rw [← map_sub,P.subtypeₗᵢ.norm_map]
  exact h

end Sketch
end BGT.Gap.Power.Rotations
