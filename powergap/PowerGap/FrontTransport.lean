/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontStill

/-! Restriction preserves separation when the words nearly fix the missing columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ F] {t : Finset I} {r y : ℕ} {b : I}

variable [DecidableEq (Rot E)] [DecidableEq (Rot F)] {W : Finset (Rot F)}
    {P : Submodule ℝ F}

theorem track_packed (a : Tracks s A B L R δ) (d : 0 ≤ δ)
    (sub : W ⊆ (relatives s A)^l) (sep : UDSeparated W ρ)
    (inside : P ≤ L.toLinearMap.range) (near : ∀ U ∈ W, Quiet P U η)
    (z : 0 ≤ η) (pos : 0 ≤ σ) (gap : σ + 2*(l*(2*δ)) + 2*η ≤ ρ) :
    ∃ T ⊆ (relatives s B)^l, UDSeparated T σ ∧ T.card = W.card ∧
      ∀ X ∈ T, ∃ U ∈ W, Shadows L U X ((l:ℝ)*(2*δ)) ∧ Quiet P U η := by
  choose Y mem lift using fun i : ↥W => track_relatives a (sub i.prop)
  have v : Tracks W.attach (fun i => (i:Rot F)) Y L L ((l:ℝ)*(2*δ)) := fun i _ => lift i
  have far (i j : ↥W) (dif : i ≠ j) : σ < ud (Y i) (Y j) := by
    by_contra! small
    apply (sep _ i.prop _ j.prop (fun q => dif (Subtype.ext q))).not_ge
    exact v.with_columns (mem_attach _ _) (mem_attach _ _) pos (by positivity)
      (by positivity) gap small ((near _ i.prop).difference (near _ j.prop) inside z)
  refine ⟨W.attach.image Y,?_,?_,?_,?_⟩
  · intro X x
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    exact mem i
  · intro X x Z e diff
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact far i j (fun v => diff (congrArg Y v))
  · refine (card_image_iff.mpr ?_).trans card_attach
    intro i _ j _ eq
    by_contra ne
    have h := far i j ne
    rw [eq,ud,sub_self,norm_zero] at h
    exact h.not_ge pos
  intro X x
  obtain ⟨i,_,rfl⟩ := mem_image.mp x
  exact ⟨i,i.prop,lift i,near _ i.prop⟩


end Front
end BGT.Gap.Power.Rotations
