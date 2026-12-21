/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermLabels
public import PowerGap.TermCentral
public import PowerGap.LocalChunkBridge
public import PowerGap.LocalDescent

/-! Projected words inherit the gap and the local packing estimate. -/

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

variable [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {F₀ G₀ : Finset (Rot P)}

omit [DecidableEq (Rot E)] in
theorem TerminalScalar.restricted_gap
    (p : TerminalScalar D J P ε ρ)
    (a : ∀ X ∈ F₀^k, ∃ U ∈ D, Both P U X 1 σ)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε)
    (lim : ρ ≤ 1) (e : ε ≤ 1)
    (room : 4*σ+δ ≤ ρ) (margin : 6*σ+2*ε ≤ η) : CentralGap F₀ k δ η := by
  intro X x h Y y
  obtain ⟨U,u,b⟩ := a _ x
  obtain ⟨V,v,c⟩ := a _ y
  have f : ud U 1 ≤ ρ := by
    have z := b.distance (Both.one P sp) sp h (le_refl _)
    simpa [ud] using z.trans (by simpa [ud] using room)
  exact (p.main_ce u v f lim e ep sp b.main c.main).trans margin

omit [DecidableEq (Rot E)] in
theorem TerminalScalar.restricted_fine
    (p : TerminalScalar D J P ε ρ)
    (a : ∀ X ∈ F₀, ∃ U ∈ T, Both P U X 1 σ)
    (pair : ∀ U ∈ T, ∀ V ∈ T, U⁻¹*V ∈ D)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε)
    (room : 4*σ+4*δ ≤ ρ) (margin : 2*σ+(2*ε+((2:ℝ)^l)⁻¹) ≤ η)
    (price : (l+3)*finrank ℝ E ≤ k) : FineCells F₀ η δ (2^k) := by
  intro A sub sep X x close
  choose R h w using fun Y : A => a _ (sub Y.property)
  obtain ⟨f,num,col⟩ := p.labels (s:=univ) (f:=R) (g₀:=fun Y : A => Y.val)
    (fun i _ j _ => pair _ (h i) _ (h j)) (fun i _ => (w i).main) ep sp l
  have inj : Set.InjOn f (univ : Finset A) := by
    intro Y hy Z hz e
    have d : ud Y.val Z.val ≤ 4*δ := by
      have z := ud.tri Y.val X Z.val
      rw [ud.symm X] at z
      linarith only [z,close _ Y.property,close _ Z.property]
    have i : ud (R Y) (R Z) ≤ ρ := by
      have v := (w Y).distance (w Z) sp d (le_refl _)
      exact v.trans (by simpa [ud] using room)
    by_contra ne
    exact (sep _ Y.property _ Z.property (fun t => ne (Subtype.ext t))).not_ge
      ((col Y hy Z hz e i).trans margin)
  rw [card_image_of_injOn inj,card_univ,Fintype.card_coe] at num
  exact num.trans (Nat.pow_le_pow_right (by decide) price)

end Sketch
end BGT.Gap.Power.Rotations
