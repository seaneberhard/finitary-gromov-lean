/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermAlphabet
public import PowerGap.TermReject
public import PowerGap.TermRestricted

/-! Count restricted letters by making two passes over the spectral blocks. -/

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

variable {c : Finset (Finset (Spectrum.Axis P))}

variable {u₀ t w₀ : ℕ}
set_option exponentiation.threshold 120000000

set_option maxHeartbeats 800000 in
theorem terminal_end
    [Nontrivial P]
    (p : TerminalScalar D J P ε ρ)
    (one : 1 ∈ T) (sym : T⁻¹ = T)
    (words : T^(2^(u₀^806436)) ⊆ S) (inside : S ⊆ D)
    (pair : ∀ U ∈ S, ∀ V ∈ S, U⁻¹*V ∈ D)
    (a : ∀ X ∈ F₀, ∃ U ∈ T, Both P U X 1 θ)
    (sub : ∀ X ∈ F₀, X ∈ subspaceGroup (axesIn L c))
    (sub' : ∀ X ∈ F₀, X ∈ subspaceGroup (tailAxes L c))
    (f : Spectrum.Selection (angleValues L) g m c)
    (sep : UDSeparated F₀ (invPower (u₀^18000000) 5))
    (sp : 0 ≤ σ) (ep : 0 ≤ ε) (dp : 0 ≤ θ)
    (lim : ρ ≤ 1) (e : ε ≤ 1) (time : (↑(2^(u₀^806436):ℕ):ℝ)*θ ≤ σ)
    (room : 4*σ+4*invPower (u₀^18000000) 5 ≤ ρ)
    (margin : 6*σ+2*ε ≤ wordEps (u₀^806418))
    (fit : 2*σ+(2*ε+((2:ℝ)^l)⁻¹) ≤ wordEps (101*u₀^806400))
    (price : (l+3)*finrank ℝ E ≤ w₀)
    (first : TermPayment u₀ w₀ (2*m) c.card)
    (second : TermPayment u₀ w₀ (univ \ c.biUnion id).card 1)
    (big : 6000001 ≤ t) (lo : t^14600000 ≤ u₀) (hi : u₀^2 ≤ 2^t)
    (dim : finrank ℝ P ≤ u₀^3000001)
    (rich : u₀*u₀^3000001 ≤ w₀)
    (tiny : 2*dR P*wordEps (u₀^806442) ≤ invPower (u₀^18000000) 5) :
    F₀.card < 2^(u₀^3*(u₀^3*w₀)) := by
  have lift := both_alphabet one sym dp a words time
  have h : 0 ≤ invPower (u₀^18000000) 5 := by unfold invPower power;positivity
  have gap := p.restricted_gap (fun X x => by
    obtain ⟨U,y,z⟩ := lift X x
    exact ⟨U,inside y,z⟩) sp ep lim e
    (show 4*σ+invPower (u₀^18000000) 5 ≤ ρ by linarith only [h,room]) margin
    (F₀:=addInverses F₀) (k:=2^(u₀^806436))
  have pay := p.restricted_fine lift pair sp ep room fit price
  obtain ⟨x,y,z⟩ := addInverses_properties F₀
  exact lt_of_not_ge (fun many => terminal_reject first second f
    (addInverses_inside sub) (addInverses_inside sub') x y big lo hi dim
    gap pay z sep many rich tiny)

end Sketch
end BGT.Gap.Power.Rotations
