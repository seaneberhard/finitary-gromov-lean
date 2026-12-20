/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Record

/-! Conjugating the recorded letters by a short word increases the projection error linearly. -/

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
omit [FiniteDimensional ℝ E]

theorem stable_word (f : Fixed D id A ε) (w : W ∈ D^q) :
    ‖A-act W A‖ ≤ (q:ℝ)*ε := by
  induction q generalizing W with
  | zero =>
    rw [pow_zero] at w
    have e : W = 1 := mem_singleton.mp w
    simp [e,act]
  | succ q ih =>
    rw [pow_succ'] at w
    obtain ⟨U,hu,Y,hy,rfl⟩ := mem_mul.mp w
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,act_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (act U A) _).trans (add_le_add ?_ ?_)
    · have z := f _ hu
      rw [commError_as_conjugate] at z
      exact z
    rw [act_isometry]
    exact ih hy

theorem stable_letter (f : Fixed (relatives s F) id A ε)
    (w : W ∈ (relatives s F)^q) {x y : L} (hx : x ∈ s) (hy : y ∈ s) :
    commError A ((F x*W)⁻¹*(F y*W)) ≤ (2*(q:ℝ)+1)*ε := by
  have h := f _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩ :
    (F x)⁻¹*F y ∈ relatives s F)
  rw [id,comm_relative] at h
  rw [comm_relative,act_mul,act_mul,show (2*(q:ℝ)+1)*ε = q*ε+ε+q*ε by ring]
  refine (three_distances _ _ (act (F x) A) (act (F y) A)).trans
    (add_le_add (add_le_add ?_ h) ?_)
  · rw [act_isometry,norm_sub_rev]
    exact stable_word f w
  rw [act_isometry,norm_sub_rev]
  exact stable_word f w

end Sketch
end BGT.Gap.Power.Rotations
