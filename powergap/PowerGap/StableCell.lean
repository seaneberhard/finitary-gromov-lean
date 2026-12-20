/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StableLetter
public import PowerGap.CaptureCost

/-! Freeze an invariant subspace by recording the compressed action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {L : Type} {s r : Finset L} {F : L → Rot E} {D : Finset (Rot E)}
  [DecidableEq (Rot E)] {q : ℕ} {W : Rot E} {t i h : ℕ} {big : 6000001 ≤ t}
variable [Finite L] {l : ℕ} {ρ : ℝ}

theorem freeze_relative (ne : r.Nonempty) (inc : r ⊆ s)
    (f : Fixed (relatives s F) id P.starProjection ε) (w : W ∈ (relatives s F)^q)
    (p : 0 ≤ δ) (bd : (2*(q:ℝ)+1)*ε ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ τ)
    (ρ : ℝ) :
    ∃ z ⊆ r, z.Nonempty ∧
      price r F ρ ≤ 2^((l+3)*(finrank ℝ P)^2)*price z F ρ ∧
      ∀ a ∈ z, ∀ c ∈ z, ∀ v ∈ P, ‖((F a*W)⁻¹*(F c*W)) v-v‖ ≤ τ*‖v‖ := by
  obtain ⟨x,hx⟩ := ne
  let B := fun a => (F x*W)⁻¹*(F a*W)
  have fixed : Fixed r B P.starProjection δ :=
    fun a ha => (stable_letter f w (inc hx) (inc ha)).trans bd
  obtain ⟨g,c,h⟩ := record fixed p fit le_rfl
  obtain ⟨z,sub,n,keep,k⟩ := select_color g r (fun a => op (F a)) ρ ⟨x,hx⟩
  refine ⟨z,sub,n,keep.trans (Nat.mul_le_mul_right _ c),fun a ha y hy v hv => ?_⟩
  have m := h y (sub hy) a (sub ha) (k y hy a ha) ⟨v,hv⟩
  change ‖(F x*W).symm ((F y*W) v)-(F x*W).symm ((F a*W) v)‖ ≤ τ*‖v‖ at m
  rw [← map_sub,LinearIsometryEquiv.norm_map] at m
  rw [← (F a*W).norm_map (((F a*W)⁻¹*(F y*W)) v-v),map_sub]
  change ‖(F a*W) ((F a*W).symm ((F y*W) v))-(F a*W) v‖ ≤ _
  rwa [LinearIsometryEquiv.apply_symm_apply]

theorem freeze_precision (big : 6000001 ≤ t) :
    ((2:ℝ)^(t^10))⁻¹+2*(tower t 1164750)⁻¹ ≤ (tower t 9)⁻¹ := by
  have a := tower_mono big (by decide : 10 ≤ 1164750)
  have p := tower_pos t 10
  have b := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big 9 (by decide))
  change (tower t 10)⁻¹+_ ≤ _
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (inv_anti₀ p a) (by norm_num))) |>.trans ?_
  rw [← one_add_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ p (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_right (show 1+2 ≤ tower t 9 by norm_num; exact b) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
