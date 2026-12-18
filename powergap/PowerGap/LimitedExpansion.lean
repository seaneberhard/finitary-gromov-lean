/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PackingUpgrade

/-! The covering number only enters the block selection when a separated set is lifted back to the original rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {n h r w p : ℕ} (a : Schedule n h r w)

def LimitedExpansion (p c : ℕ) : Prop :=
  ∀ {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)),
    0 < finrank ℝ E → finrank ℝ E + i*r ≤ n → h ≤ 32*n*finrank ℝ E →
    Dense n h r (finrank ℝ E) (price s U (a.ρ i)) →
    2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) →
    ¬ Splits a i s U →
    ∃ q : ℕ, 2*q ≤ p ∧ ∃ t ⊆ (relatives s U)^q, 2^c < t.card ∧
      ∀ X ∈ t, ∀ Y ∈ t, X ≠ Y →
        2*(2*(q:ℝ)*a.δ i + ((p:ℝ)^100)⁻¹) < ‖op X-op Y‖

theorem limited_of_expansion {c : ℕ} (fine : a.ρ 0 ≤ 1/2000) (expand : LimitedExpansion a p c) :
    LimitedPacking p n (2^h) c := by
  classical
  intro F _ _ _ _ A B dim size sep _ cover
  by_contra! many
  let W := fun x : A => (x:F ≃ₗᵢ[ℝ] F)
  have many' : 2^h ≤ price univ W (a.ρ 0) := by
    apply many.trans
    rw [← Fintype.card_coe A,← card_univ]
    apply card_le_cost
    intro i _ j _ ne
    exact fine.trans_lt (sep i i.prop j j.prop (fun e => ne (Subtype.ext e)))
  obtain ⟨i,E,e₁,e₂,e₃,s,U,L,R,_,pos,space,tracks,high,rank,mass,stop⟩ :=
    selection a dim many'
  obtain ⟨q,room,t,sub,big,apart⟩ := expand i s U pos space rank high mass stop
  have nn := a.nonneg i (by omega)
  exact big.not_ge ((packing_lift tracks (fun x _ => x.prop) room cover
    (by positivity) t sub apart).trans size)

end BGT.Gap.Power.Rotations
