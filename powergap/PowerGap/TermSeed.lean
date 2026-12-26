/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkIndependent
public import PowerGap.TermSizes
public import PowerGap.TermFill
public import PowerGap.TermMass

/-! Turn the spectral mass bound into the two paid collections. -/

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

variable [DecidableEq (Rot E)]
  {F₀ G₀ : Finset (Rot P)}

variable {c : Finset (Finset (Spectrum.Axis P))}

variable {u t w e h : ℕ}
set_option exponentiation.threshold 120000000


omit [DecidableEq (Rot E)] in
theorem TerminalSize.choose [Nontrivial E] (p : TerminalSize u (finrank ℝ E) e h)
    (sh : Shadows P.subtypeₗᵢ W L (4*termE u 757740))
    (light : Disc.AtLevel u 758000 W)
    (near : commError P.starProjection W ≤ termE u 757740)
    (tiny : termE u 757740 < 1) (pilot : FastPilot u) :
    ∃ c : Finset (Finset (Spectrum.Axis P)),
      Spectrum.Selection (angleValues L) (invPower u 6000000) (u^(e-757900)) c ∧
      TermPayment u (finrank ℝ E*u^1505991) (2*u^(e-757900)) c.card ∧
      TermPayment u (finrank ℝ E*u^1505991) (univ \ c.biUnion id).card 1 := by
  have b := p.big
  have y := p.room P.finrank_le
  have bound : bulkSaving e + Disc.excessDegree u (finrank ℝ E) 758000 + 3 ≤ 758000 := by
    unfold bulkSaving Disc.excessDegree Disc.prefixDegree
    by_cases high : 2850000 ≤ e
    · have many : u^2850000 ≤ finrank ℝ E :=
        (Nat.pow_le_pow_right (by omega : 0 < u) high).trans p.floor
      rw [if_pos high,if_pos many]
      decide
    rw [if_neg high]
    split <;> decide
  have thin := Spectrum.independent_scattering b (κ := 757740) (L₀ := 758000)
    (r := 757900) (M := bulkSaving e) (by decide) (by decide) p.ceil
    (by decide) bound near tiny sh light
  have f : Rotations.Separated univ (angleValues L) (invPower u 6000000) :=
    fun _ _ j z => (z (mem_univ _)).elim
  have size : (Fintype.card (Spectrum.Axis P):ℝ)*invPower u 6000000 ≤ invPower u 2600000 := by
    rw [Fintype.card_fin];exact y
  obtain ⟨c,g,_,w,s⟩ := thin.fill (invPower_pos b _) size (by positivity) f
  rw [card_univ,Fintype.card_fin] at w
  exact ⟨c,g,first_fee pilot b p.high p.stop p.floor p.ceil p.dim (w.trans P.finrank_le),
    second_fee pilot b p.high p.stop p.floor s⟩

end Sketch
end BGT.Gap.Power.Rotations
