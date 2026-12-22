/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermPick
public import PowerGap.TermTurn
public import PowerGap.TermRelative
public import PowerGap.TermTolls
public import PowerGap.TermRadius

/-! Select a paired alphabet while accounting for each record separately. -/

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
  {C D S T : Finset (Rot E)} 

variable {L N : Rot P} {R T₀ : Rot Pᗮ} {σ τ : ℝ}

variable {I : Type} [Finite I] {s b : Finset I} {f g' : I → Rot E}

variable [DecidableEq (Rot E)] {t u w : ℕ}
set_option exponentiation.threshold 120000000

def frontPrice (u r d : ℕ) := (u^40+3)*(d+r^2)+(u^787840+3)*d

set_option maxHeartbeats 750000 in
theorem terminal_front
    (p : TerminalScalar D J P (termE u 788180) (invPower u 72000000))
    (big : 6000001 ≤ u) (z : Shadows P.subtypeₗᵢ W L (4*termE u 788180))
    (pair : ∀ i ∈ s, ∀ j ∈ s, (f i)⁻¹*f j ∈ T) (inside : T ⊆ D)
    (turns : ∀ i ∈ s, ∀ j ∈ s, (turn W (f i))⁻¹*turn W (f j) ∈ D)
    (left : ∀ i ∈ s, g' i ∈ halfGroup P) (right : ∀ i ∈ s, g' i ∈ halfGroup Pᗮ)
    (corr : ∀ i ∈ s, ud (f i) (g' i) ≤ 4*termE u 788180)
    (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → fixedR u < ud (f i) (f j))
    (tight : ∀ i ∈ s, ∀ j ∈ s, ud (turn W (f i)) (turn W (f j)) ≤ invPower u 72000000) :
    ∃ b, Shrink s b (2^(frontPrice u (finrank ℝ Pᗮ) (finrank ℝ E))) ∧
      (∀ i ∈ b, ∀ j ∈ b, i ≠ j → invPower (u^17000000) 5 < ud (g' i) (g' j)) ∧
      ∀ X ∈ relatives b g', MatchWord T P L X (termE u 787720) (termE u 40) := by
  obtain ⟨_,_,_,bound,fine,margin,_⟩ := termE_small big
  have e := (termE_pos u 788180).le
  have r := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) e
  obtain ⟨h,v,y,d⟩ := p.keep (f:=f) e r (fun i x j b => inside (pair i x j b))
    left right corr ne sep (terminal_radius big).2.2.1 fine
  obtain ⟨b,x,c⟩ := p.turns (f:=f) (g':=g') e r z (fun i a j l => turns _ (v.1 a) _ (v.1 l))
    (fun _ a => left _ (v.1 a)) (fun _ a => corr _ (v.1 a)) v.2.1
    (fun _ a _ l => tight _ (v.1 a) _ (v.1 l)) margin
  have q := v.trans x
  rw [← pow_add] at q
  refine ⟨b,q,fun _ a _ l => d _ (x.1 a) _ (x.1 l),?_⟩
  exact relative_match (f:=f) (fun _ a _ l => pair _ (q.1 a) _ (q.1 l))
    (fun _ a => left _ (q.1 a)) (fun _ a => right _ (q.1 a))
    (fun _ a => corr _ (q.1 a)) bound c (y.sub x.1)

end Sketch
end BGT.Gap.Power.Rotations
