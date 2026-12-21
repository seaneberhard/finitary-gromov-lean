/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermCorrect
public import PowerGap.TermShrink
public import PowerGap.RotationDistance

/-! Use a second column record to align the conjugates at high precision. -/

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

omit [FiniteDimensional ℝ E] [Finite I] in
theorem terminal_turn (L N : Rot E) (W : Rot E) :
    ce (L⁻¹*N) W = ud (turn W L) (turn W N) := by
  unfold turn ce
  rw [← ud.left L,← ud.right N⁻¹]
  rw [ud.symm]
  congr 1 <;> group

theorem TerminalScalar.turns (p : TerminalScalar D J P ε ρ)
    (ep : 0 ≤ ε) (sp : 0 ≤ σ) (w : Shadows P.subtypeₗᵢ W L σ)
    (a : ∀ i ∈ s, ∀ j ∈ s, (turn W (f i))⁻¹*turn W (f j) ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ σ)
    (ne : s.Nonempty) (tight : ∀ i ∈ s, ∀ j ∈ s, ud (turn W (f i)) (turn W (f j)) ≤ ρ)
    (fine : 6*σ+2*ε+((2:ℝ)^l)⁻¹ ≤ η) :
    ∃ b, Shrink s b (2^((l+3)*finrank ℝ E)) ∧
      ∀ i ∈ b, ∀ j ∈ b, ce ((actionAt P (g' i))⁻¹*actionAt P (g' j)) L ≤ η := by
  let v := fun i => turn L (actionAt P (g' i))
  have h (i) (x : i ∈ s) :
      Shadows P.subtypeₗᵢ (turn W (f i)) (v i) (σ+(σ+σ)) := by
    have y := lift_half (left _ x) (corr _ x)
    exact (y.mul w).mul y.symm
  obtain ⟨b,r,t⟩ := p.shrink (f:=fun i => turn W (f i)) (g₀:=v) a h ep (by positivity) ne l
  refine ⟨b,r,fun i x j y => ?_⟩
  rw [terminal_turn]
  exact (t _ x _ y (tight _ (r.1 x) _ (r.1 y))).trans (by linarith only [fine])

end Sketch
end BGT.Gap.Power.Rotations
