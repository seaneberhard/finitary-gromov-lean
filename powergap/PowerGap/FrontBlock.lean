/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNoLeaves

/-! Forcing a robust large block, with no lower bound on the ranks of the frozen leaves beyond the split cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {v b m i r z h a t w D R : ℕ} {ε κ μ : ℝ}
    [DecidableEq (Rot E)] {G C S T : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

variable {P J : ℕ} [FiniteDimensional ℝ E] [Nontrivial E]
    {u : Model E} {d f : Finset u.idx}

theorem Grid.find {y c₀ r₀ : ℕ} (a : Grid t n k b P J q p v D R z w r η ε)
    (v₀ : Case G W l n h c₀) (dur : 2^(t^8) ≤ P)
    (length : P^4*2 ≤ l)
    (lower : r₀ ≤ finrank ℝ E) (bound : n ≤ J*r₀)
    (sched : Schedule n 1 r₀ 0) (cap : ∀ i, i*r₀ < n → sched.δ i ≤ σ)
    (apart : invPower n 5 + 2*(2*σ) ≤ 1/2000)
    (fit : 2*((P:ℝ)^4*(2*(2*σ))+((l:ℝ)^100)⁻¹) ≤ η) (tiny : η ≤ 1/4000)
    (cost : b*t^4+t^16*n + 3*n*y ≤ h) :
    Success sched q y G.attach (fun x => (x : Rot E)) := by
  classical
  have hi := v₀.high
  have ne : G.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hi)
  have pos := sched.initial.trans (cap 0 (by rw [zero_mul]; exact sched.np))
  let B : ↥G → Rot E := fun x => x.1
  rcases dichotomy (q:=q) (h:=y) (B:=B) (attach_nonempty_iff.mpr ne) lower
      v₀.dim cap with win|lost
  · exact win
  obtain ⟨s,u,o⟩ := lost
  have fee₀ : fee (finrank ℝ E) r₀ y ≤ 3*n*y :=
    Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ v₀.dim))
  have num : 2^h ≤ G.attach.card := by rw [card_attach]; exact hi
  have many := keep_many num u ((Nat.add_le_add (le_refl (b*t^4+t^16*n)) fee₀).trans cost)
  exact (a.no_leaves v₀ dur length (v₀.dim.trans bound) sched.rp (by positivity)
    apart fit tiny u.2.1 many
    (fun i _ j _ d => v₀.packed _ i.2 _ j.2 (fun e => d (Subtype.ext e)))
    (fun i _ => i.2) o).elim

end Front
end BGT.Gap.Power.Rotations
