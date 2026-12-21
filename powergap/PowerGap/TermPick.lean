/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermCorrect
public import PowerGap.TermShrink

/-! A cheap complementary record upgrades weak separation to polynomial separation. -/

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

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

theorem TerminalScalar.keep (p : TerminalScalar D J P ε ρ)
    (ep : 0 ≤ ε) (sp : 0 ≤ σ) (a : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ)
    (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → η < ud (f i) (f j))
    (small : 2*σ+δ ≤ ρ) (fine : 6*σ+2*ε+2*((2:ℝ)^l)⁻¹ ≤ η) :
    ∃ b, Shrink s b (2^((l+3)*(finrank ℝ E+(finrank ℝ Pᗮ)^2))) ∧
      Tight b (fun i => actionAt Pᗮ (g' i)) ((2:ℝ)^l)⁻¹ ∧
      ∀ i ∈ b, ∀ j ∈ b, i ≠ j → δ < ud (g' i) (g' j) := by
  have y (i) (x : i ∈ s) := half_joint (left _ x) (right _ x) (corr _ x)
  obtain ⟨t,k,w⟩ := p.shrink a (g₀:=fun i => actionAt P (g' i))
    (fun i x => (y _ x).main) ep sp ne l
  obtain ⟨b,h,z⟩ := tail_shrink k.2.1 (fun i => actionAt Pᗮ (g' i)) l
  have m := k.trans h
  rw [← pow_add,← Nat.mul_add] at m
  refine ⟨b,m,z,?_⟩
  intro i x j q e
  by_contra! d
  have near : ud (f i) (f j) ≤ ρ := by
    have s₀ := ud.tri (f i) (g' i) (f j)
    have s₁ := ud.tri (g' i) (g' j) (f j)
    rw [ud.symm (g' j)] at s₁
    linarith only [s₀,s₁,corr i (m.1 x),corr j (m.1 q),small,d]
  have i₀ := w _ (h.1 x) _ (h.1 q) near
  exact (sep _ (m.1 x) _ (m.1 q) e).not_ge
    (((y _ (m.1 x)).distance (y _ (m.1 q)) sp i₀ (z _ x _ q)).trans (by linarith only [fine]))

end Sketch
end BGT.Gap.Power.Rotations
