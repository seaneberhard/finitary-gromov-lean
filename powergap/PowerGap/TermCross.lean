/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermOuter
public import PowerGap.LocalTransfer

/-! The first transfer removes the complementary motion to exponential precision. -/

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

variable [DecidableEq (Rot E)] [Nontrivial E] {t : ℕ}
set_option exponentiation.threshold 90000000

theorem terminal_cross (p : TerminalScalar D J P ε ρ)
    (a : ∀ X ∈ relatives s g', MatchWord T P L X σ δ)
    (sub : T^(2^(t^8)+2^(t^8)) ⊆ D)
    (sp : 0 ≤ σ) (ep : 0 ≤ ε) (lim : ρ ≤ 1) (e : ε ≤ 1)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^14350000) (dim : finrank ℝ E ≤ n)
    (fine : k+t^7 ≤ 2^(t^2))
    (room : (↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*σ+invPower n 5 ≤ ρ)
    (price : 6*((↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*σ)+2*ε+
      ((↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*δ+(↑(2^(t^8)+2^(t^8) : ℕ):ℝ)*δ) ≤ ((2:ℝ)^(t^8))⁻¹)
    (small : δ ≤ 1/4) (ne : s.Nonempty)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 5 < ud (g' i) (g' j)) :
    ∃ A, UDSeparated A (invPower n 5) ∧
      s.card ≤ A.card^(t^4)*2^(t^16*finrank ℝ E) ∧
      ∀ X ∈ A, MatchWord (T^(2^(t^8))) P L X ((↑(2^(t^8):ℕ):ℝ)*σ) ((2:ℝ)^k)⁻¹ := by
  have gap := outer_gap p sub a sp ep lim e room price
  obtain ⟨A,w,z,c⟩ := (half_action Pᗮ).transfer (b:=univ) (fun _ x => (a _ x).right) big lo hi
    dim le_rfl fine gap (fun _ x _ _ => (a _ x).short.trans small) ne rfl sep
  refine ⟨A,z,c,fun X x => ?_⟩
  obtain ⟨v,r⟩ := mem_filter.mp (w x)
  have q := match_words a _ X v
  exact ⟨q.left,q.right,q.lift,q.align,r () (mem_univ _)⟩

end Sketch
end BGT.Gap.Power.Rotations
