/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRatio

/-! The abstract price parameter in the scalar reduction includes counting labels. Negative threshold makes each cell a singleton. -/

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

variable [Finite I] {r y b : ℕ} {u : Finset I}

theorem price_labels (s : Finset I) (B : I → Rot E) : price s B (-1) = s.card := by
  apply le_antisymm (cost_le_card _ _ _)
  exact card_le_cost (fun _ _ _ _ _ => lt_of_lt_of_le (by norm_num) (norm_nonneg _))

theorem labels_keep (ne : s.Nonempty) (sub : u ⊆ s)
    (keep : price s B (-1) ≤ 2^b * price u B (-1)) : Shrink s u (2^b) := by
  rw [price_labels,price_labels] at keep
  refine ⟨sub,?_,keep⟩
  apply card_pos.mp
  by_contra! small
  rw [show u.card=0 by omega,mul_zero] at keep
  exact (card_pos.mpr ne).not_ge keep

variable [FiniteDimensional ℝ E]

theorem Resists.stable (h : Resists s B r y ρ) (ne : s.Nonempty) (room : b ≤ r*y) :
    NoSplitAfter s B r b (-1) ρ := by
  intro u sub keep i hi P x z a v
  have stay := raise_cost (labels_keep ne sub keep) room
  exact (h u stay).2 i hi P x z ⟨a,v⟩


end Front
end BGT.Gap.Power.Rotations
