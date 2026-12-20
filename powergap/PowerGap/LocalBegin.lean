/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalLadder

/-! Initialization by a single record of deep commutators and termination by separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

theorem ProbeCost.start (pr : ProbeCost E p j ε δ)
    (ne : s.Nonempty) (u : relatives s R = C)
    (pos : 0 < N) (unit : f h 1)
    (cut : ∀ i₀ ∈ s, ∀ W ∈ (localLevel f a₀ C h)^p, ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅(R i₀)⁻¹*R i,W⁆) ε) :
    ∃ b, Shrink s b (N^j) ∧
      Centered (relatives b R) (localLevel f a₀ (relatives b R) h) δ := by
  obtain ⟨i₀,h₀⟩ := ne
  have ne : s.Nonempty := ⟨i₀,h₀⟩
  have one : 1 ∈ C := u ▸ rel_one (R := R) ne
  obtain ⟨b,c,t⟩ := pr.shrink (level_one one unit) ne (cut _ h₀) pos
  refine ⟨b,c,?_⟩
  intro W w X x
  obtain ⟨i,hi,k,hk,rfl⟩ := unpack x
  rw [show (R i)⁻¹*R k = ((R i₀)⁻¹*R i)⁻¹*((R i₀)⁻¹*R k) by group]
  exact t i hi k hk W (level_mono ((rel_sub c.1).trans u.subset) w)

omit [DecidableEq (Rot E)] in
theorem Tight.single (a : Tight b R ρ) (u : b ⊆ s)
    (sep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ρ < ud (R i) (R k)) : b.card ≤ 1 :=
  Finset.card_le_one.mpr fun i hi k hk => by_contra fun ne =>
    not_lt_of_ge (a i hi k hk) (sep _ (u hi) _ (u hk) ne)

end Sketch
end BGT.Gap.Power.Rotations
