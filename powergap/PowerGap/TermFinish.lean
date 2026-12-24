/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermEnd
public import PowerGap.TermMake
public import PowerGap.TermRadius

/-! Conclude the terminal bound after the complementary transfer. -/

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

variable {u t w : ℕ}
set_option exponentiation.threshold 120000000

theorem terminal_finish [Nontrivial P]
    (p : TerminalScalar D J P (termE u 765770) (invPower u 72000000))
    (one : 1 ∈ T) (sym : T⁻¹ = T)
    (words : T^(2^(u^765616)) ⊆ S) (inside : S ⊆ D)
    (pair : ∀ U ∈ S, ∀ V ∈ S, U⁻¹*V ∈ D)
    (a : ∀ X ∈ C, MatchWord T P L X ε (termE u 765680))
    (ep : 0 ≤ ε) (cap : ε ≤ termE u 765710)
    (sep : UDSeparated C (invPower (u^17000000) 5))
    (f : Spectrum.Selection (angleValues L) (invPower u 6000000) m c)
    (price : finrank ℝ E*u^765641 ≤ w)
    (first : TermPayment u w (2*m) c.card)
    (second : TermPayment u w (univ \ c.biUnion id).card 1)
    (big : 6000001 ≤ t) (lo : t^14900000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (rich : u*u^3000001 ≤ w) : C.card < 2^(u^3*(u^3*w)) := by
  classical
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  have dim' := P.finrank_le.trans dim
  have pr : 0 ≤ invPower (u^18000000) 5 := by unfold invPower power;positivity
  obtain ⟨fit,small,cost⟩ := terminal_adjust_room b dim' first.1 cap
  obtain ⟨room,margin,_⟩ := terminal_radius b
  obtain ⟨A,y,z,h,l,v⟩ := adjusted_alphabet a sep f (invPower_pos b _) fit small
    ep (termE_pos _ _).le cost (termE_pos _ _).le pr margin
  obtain ⟨e,lim,_⟩ := termE_small b
  obtain ⟨time,q,i,j⟩ := end_tolls b (finrank ℝ E)
  rw [← y]
  exact terminal_end p one sym words inside pair v h l f z (termE_pos _ _).le
    (termE_pos _ _).le (termE_pos _ _).le lim e time room q i (j.trans price)
    first second big lo hi dim' rich (terminal_count b dim')

end Sketch
end BGT.Gap.Power.Rotations
