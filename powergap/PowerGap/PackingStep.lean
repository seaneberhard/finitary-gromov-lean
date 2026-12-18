/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LimitedPacking

/-! Take one actual product above each occupied center, retaining separation without any accumulation of the rounding error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
  {W D : Finset (E ≃ₗᵢ[ℝ] E)} {B : Finset (E →L[ℝ] E)}
  {n H c m p q a b : ℕ}

def Packed (W : Finset (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ U ∈ W, ∀ V ∈ W, U ≠ V → 1/2000 < ‖op U-op V‖

def CenterCover (W : Finset (E ≃ₗᵢ[ℝ] E)) (p : ℕ) (B : Finset (E →L[ℝ] E)) : Prop :=
  (∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → 1/1000 < ‖X-Y‖) ∧
    ∀ U ∈ (symmetric W)^p, ∃ X ∈ B, ‖op U-X‖ ≤ ((p:ℝ)^100)⁻¹

theorem CenterCover.step (g : CenterCover W p B)
    (fine : ((p:ℝ)^100)⁻¹ ≤ 1/4000) (pos : 0 < q) (qp : q ≤ p) (room : a*q ≤ p)
    (d : finrank ℝ E ≤ n) (pack : LimitedPacking q n H c)
    (sub : D ⊆ (symmetric W)^a) (sep : Packed D) (size : H ≤ D.card) :
    ∃ F ⊆ (symmetric W)^(a*q), Packed F ∧ 2^c < F.card := by
  classical
  let S := (symmetric D)^q
  let C := B.filter (fun X => ∃ U ∈ S, ‖op U-X‖ ≤ ((p:ℝ)^100)⁻¹)
  have incl : C ⊆ B := filter_subset _ _
  have large : 2^c < C.card := by
    by_contra! small
    apply size.not_gt
    apply pack D C d small sep (fun X hx Y hy ne => g.1 X (incl hx) Y (incl hy) ne)
    intro U hu
    obtain ⟨X,hx,h⟩ := g.2 U (sym_words sub room hu)
    exact ⟨X,mem_filter.mpr ⟨hx,_,hu,h⟩,h.trans (precision_shrink pos qp)⟩
  have ch : ∀ x : C, ∃ U ∈ S, ‖op U-x.val‖ ≤ ((p:ℝ)^100)⁻¹ :=
    fun x => (mem_filter.mp x.prop).2
  choose f mem close using ch
  have apart : ∀ x y : C, x ≠ y → 1/2000 < ‖op (f x)-op (f y)‖ :=
    fun x y ne => centers_apart fine
      (g.1 _ (incl x.prop) _ (incl y.prop) (fun e => ne (Subtype.ext e))) (close x) (close y)
  have inj : Function.Injective f := by
    intro x y e
    by_contra ne
    have l := apart x y ne
    rw [e,sub_self,norm_zero] at l
    norm_num at l
  refine ⟨C.attach.image f,?_,?_,?_⟩
  · intro U h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact sym_words sub le_rfl (mem x)
  · intro U h V k ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨y,_,rfl⟩ := mem_image.mp k
    exact apart x y (ne ∘ congrArg f)
  · rwa [card_image_of_injective _ inj,card_attach]

end BGT.Gap.Power.Rotations
