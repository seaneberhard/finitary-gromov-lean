/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCharge

/-! A cover on word tuples controls the number of separated model words meeting the marking tests. -/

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

variable {P r h b b' d : ℕ} {m : Model E} {f : I → m.Letters} {t : Finset I}

open scoped Classical
variable [DecidableEq (Rot E)] {T : Finset (Rot E)} {c : Finset m.idx}

theorem Capped.count (cap : Capped s m f q P b)
    (gap : Narrow (relatives s (fun i => m.act (f i))) (P^4) η)
    (tiny : η ≤ δ) (flags : ∀ j, Flag s m f q j → j ∈ c)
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
