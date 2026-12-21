/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermAllClose
public import PowerGap.TermChain

/-! A bound for a family of separated rotations preserving all summands. -/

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
variable {c : Finset (Finset (Spectrum.Axis E))}

variable [Nontrivial E] [DecidableEq (Rot E)] {u t B₀ : ℕ}
set_option exponentiation.threshold 90000000

set_option maxHeartbeats 800000 in
theorem terminal_reject
    (first : TermPayment u B₀ (2*m) c.card)
    (second : TermPayment u B₀ (univ \ c.biUnion id).card 1)
    (f : Spectrum.Selection (angleValues Y) g m c)
    (sub : ∀ X ∈ C, X ∈ subspaceGroup (axesIn Y c))
    (sub' : ∀ X ∈ C, X ∈ subspaceGroup (tailAxes Y c))
    (one : 1 ∈ C) (sym : C⁻¹ = C) (big : 6000001 ≤ t) (lo : t^13900000 ≤ u) (hi : u^2 ≤ 2^t)
    (dim : finrank ℝ E ≤ u^3000001)
    (gap : CentralGap C (2^(u^887600)) (invPower (u^18000000) 5) (wordEps (u^887300)))
    (pay : FineCells (C^(2^(u^887600))) (wordEps (101*u^887000)) (invPower (u^18000000) 5) (2^B₀))
    (inside : S ⊆ C) (sep : UDSeparated S (invPower (u^18000000) 5))
    (many : 2^(u^3*(u^3*B₀)) ≤ S.card)
    (rich : u*u^3000001 ≤ B₀)
    (tiny : 2*dR E*wordEps (u^887700) ≤ invPower (u^18000000) 5) :
    False := by
  have a : TermPayment u B₀ (2*m) (univ : Finset c).card := by
    rwa [card_univ,Fintype.card_coe]
  have b : TermPayment u B₀ (univ \ c.biUnion id).card (univ : Finset Unit).card := by
    simpa using second
  obtain ⟨W,w,d,v,z,h⟩ := terminal_chain a b
    (actions_inside (axesIn Y c)) sub (actions_inside (tailAxes Y c)) sub'
    one sym big lo hi dim gap pay inside sep many
    (fun i _ => action_metric i) (fun i _ => action_metric i)
    (fun i _ => (axesIn_rank Y i).trans_le (f.dims _ i.property).2)
    (fun i _ => (tailAxes_rank Y i).le) rich
  have near (X) (x : X ∈ W) :=
    allAxes_close (closed_word sub (w x)) (closed_word sub' (w x))
      (v _ x) (z _ x) (wordEps_pos _).le
  have pos : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < t) _) lo
  have low : 1 < W.card := (one_lt_pow₀ (by decide : 1 < (2:ℕ))
    (ne_of_gt ((by positivity : 0 < u*u^3000001).trans_le rich))).trans_le h
  obtain ⟨U,x,V,y,ne⟩ := Finset.one_lt_card.mp low
  have err := ud.tri U 1 V
  rw [ud.symm 1 V] at err
  exact (d _ x _ y ne).not_ge (err.trans
    ((add_le_add (near _ x) (near _ y)).trans (by linarith only [tiny])))

end Sketch
end BGT.Gap.Power.Rotations
