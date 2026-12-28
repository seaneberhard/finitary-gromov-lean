/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietPath
public import PowerGap.FrontGateHalt

/-! Choose a cluster at an intermediate stage and count all words at the last stage. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {P r h b b' d : ℕ} {m : Model E} {f : I → m.Letters} {t : Finset I}
open scoped Classical
variable {J : m.idx → Prop}
variable [DecidableEq (Rot E)] {T : Finset (Rot E)} {c : Finset m.idx}

theorem QuietLink.cluster {A : m.idx → Prop} (cap : QuietLink s m f P b A J)
    (flags : ∀ j, A j → j ∈ c)
    (ne : T.Nonempty) (inside : T ⊆ (relatives s (fun i => m.act (f i)))^(P^4))
    (mark : ∀ X ∈ T, Motion m.readAt c X (((P:ℝ)^8)⁻¹)) :
    ∃ S, Shrink T S (2^b) ∧ Cluster m.readAt (univ.filter J) S (1/2000+1/2000) := by
  choose Y w g using fun i : ↥T => m.represent f (inside i.prop)
  have u := cap T.attach Y (fun i _ => w i) (by
    intro j hj i _
    have h := mark _ i.prop j (flags j hj)
    rw [← g i,m.read_act] at h
    exact h)
  obtain ⟨v,a,z⟩ := shrink_cost (R:=fun i => m.act (m.mask J (Y i)))
    (attach_nonempty_iff.mpr ne) (by norm_num) u
  refine ⟨v.image Subtype.val,⟨?_,a.2.1.image _,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact x.prop
  · rw [card_image_of_injective _ Subtype.val_injective,← card_attach (s:=T)]
    exact a.2.2
  intro j hj X hx Z hz
  obtain ⟨i,u,rfl⟩ := mem_image.mp hx
  obtain ⟨l,w,rfl⟩ := mem_image.mp hz
  rw [← g i,← g l,m.read_act,m.read_act]
  exact (Model.in_mask (mem_filter.mp hj).2 (by norm_num : (0:ℝ) ≤ 1/4000)
    (z i u l w)).trans (by norm_num)

theorem QuietLink.finish (cap : QuietLink s m f P b J (fun _ => True))
    (flags : ∀ j, J j → j ∈ c)
    (gap : Narrow (relatives s (fun i => m.act (f i))) (P^4) η)
    (tiny : η ≤ δ)
    (inside : T ⊆ (relatives s (fun i => m.act (f i)))^(P^4))
    (sep : UDSeparated T δ)
    (mark : ∀ X ∈ T, Motion m.readAt c X (((P:ℝ)^8)⁻¹)) :
    T.card ≤ 2^b := by
  choose Y w g using fun i : ↥T => m.represent f (inside i.prop)
  have u := cap T.attach Y (fun i _ => w i) (by
    intro j hj i _
    have h := mark _ i.prop j (flags j hj)
    rw [← g i,m.read_act] at h
    exact h)
  simp only [Model.mask_all] at u
  rw [← card_attach (s:=T)]
  refine le_trans ?_ u
  apply card_le_cost
  intro i _ j _ diff
  change 1/4000 < ud (m.act (Y i)) (m.act (Y j))
  rw [g i,g j]
  by_contra! close
  exact (sep _ i.prop _ j.prop (fun v => diff (Subtype.ext v))).not_ge
    ((gap _ (inside i.prop) _ (inside j.prop) close).trans tiny)

end Front
end BGT.Gap.Power.Rotations
