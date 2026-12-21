/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermLabels
public import PowerGap.LocalChoice

/-! Monochromatic subfamilies for the main action and the complementary action. -/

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

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s : Finset I} {f : I → Rot E} {g₀ : I → Rot P}

omit [FiniteDimensional ℝ E] [Finite I] in
theorem shrink_label (h : s.Nonempty) (f : I → ℕ) (small : (s.image f).card ≤ k) :
    ∃ b, Shrink s b k ∧ ∀ i ∈ b, ∀ j ∈ b, f i = f j := by
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (h.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ small)
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  exact fun _ x _ y => (mem_filter.mp x).2.trans (mem_filter.mp y).2.symm

theorem TerminalScalar.shrink (p : TerminalScalar D J P ε ρ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (b : ∀ i ∈ s, Shadows P.subtypeₗᵢ (f i) (g₀ i) σ) (ep : 0 ≤ ε) (sp : 0 ≤ σ)
    (ne : s.Nonempty) (l : ℕ) :
    ∃ t, Shrink s t (2^((l+3)*finrank ℝ E)) ∧
      ∀ i ∈ t, ∀ j ∈ t, ud (f i) (f j) ≤ ρ →
        ud (g₀ i) (g₀ j) ≤ 2*σ+(2*ε+((2:ℝ)^l)⁻¹) := by
  obtain ⟨u,h,t⟩ := p.labels a b ep sp l
  obtain ⟨v,c,w⟩ := shrink_label ne u h
  exact ⟨v,c,fun i x j y => t i (c.1 x) j (c.1 y) (w _ x _ y)⟩

theorem tail_shrink (h : s.Nonempty) (f : I → Rot E) (l : ℕ) :
    ∃ b, Shrink s b (2^((l+3)*(finrank ℝ E)^2)) ∧ Tight b f ((2:ℝ)^l)⁻¹ := by
  have u := unit_family_cost s (fun i => op (f i)) (fun _ _ => norm_op _) l
  rw [BGT.Walks.end_dim] at u
  exact shrink_cost h (by positivity) u

end Sketch
end BGT.Gap.Power.Rotations
