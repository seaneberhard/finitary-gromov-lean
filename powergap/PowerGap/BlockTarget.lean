/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Gain
public import PowerGap.TraceBlock
public import PowerGap.Spacing

/-! Reducing strict gain to the case of one large block without affordable almost preserved decompositions. This file states the remaining packing question as a hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {n h r w p : ℕ} (a : Schedule n h r w)

/-- Show expansion at some length in the embedded block. Neither a
group nor a covering family of centers is present in this hypothesis. -/
def Expansion (p : ℕ) : Prop :=
  ∀ {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)),
    0 < finrank ℝ E → finrank ℝ E + i*r ≤ n → h ≤ 32*n*finrank ℝ E →
    Dense n h r (finrank ℝ E) (price s U (a.ρ i)) →
    2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) →
    ¬ Splits a i s U →
    ∃ q : ℕ, 2*q ≤ p ∧ ∃ t ⊆ (relatives s U)^q, 2^(n^2) < t.card ∧
      ∀ X ∈ t, ∀ Y ∈ t, X ≠ Y →
        2*(2*(q:ℝ)*a.δ i + ((p:ℝ)^100)⁻¹) < ‖op X-op Y‖

theorem Schedule.nonneg (i : ℕ) (hi : i*r < n) : 0 ≤ a.δ i := by
  induction i with
  | zero => exact a.initial
  | succ i ih =>
    have e := a.error i hi
    have before : i*r < n := by rw [Nat.succ_mul] at hi; omega
    exact (add_nonneg (ih before) (mul_nonneg (by norm_num) (a.range i before).1)).trans e

theorem packing_of_expansion (fine : a.ρ 0 ≤ 1/2000) (expand : Expansion a p) :
    RotationPacking p n (2^h) := by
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

/-- The unresolved expansion input in a form uniform over all starting
thresholds. An admissible schedule may be chosen separately for each
triple of integers. -/
def BlockExpansion : Prop :=
  ∃ N : ℕ, ∀ n m h : ℕ, N ≤ n → n^24 ≤ m^25 → n^119999 ≤ h^60000 →
    ∃ (r w : ℕ) (a : Schedule n h r w), a.ρ 0 ≤ 1/2000 ∧ Expansion a (2^m)

theorem BlockExpansion.saving (h : BlockExpansion) : RotationSaving := by
  obtain ⟨N,H⟩ := h
  refine ⟨N,fun n m h hn h₁ h₂ => ?_⟩
  obtain ⟨r,w,a,fine,expand⟩ := H n m h hn h₁ h₂
  exact packing_of_expansion a fine expand

universe u

theorem gain_of_expansion (h : BlockExpansion) :
    ∃ c : ℝ, ∀ α : ℝ, 0 < α → α ≤ gain → Certificate.{u} α c :=
  gain_of_rotations h.saving

end BGT.Gap.Power.Rotations
