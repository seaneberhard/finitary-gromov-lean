/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WordDegree

/-! The degree grows linearly in the cutoff for the order and in the number of sampled tuples. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B C : Type} {N M H m L t : ℕ} [Fintype B] [Fintype C]

theorem kernel_degree (x : C → ℂ) (i : C) (p : C → B) (L m : ℕ) :
    Word (2*L*Fintype.card C*m) (fun z => kernel L m x (ratios z i p)) := by
  let v (j : C) (z : B → ℂ) := axis L (ratios z i p j * conj (x j))
  have u (j : C) : Word (2*L) (v j) :=
    (((Word.idx (p j)).mul (Word.invIdx (p i))).right _).axis_degree L
  have h := (Word.prod univ v (fun j _ => u j)).pow m
  rw [card_univ] at h
  exact h

def orderDegree (N t M m : ℕ) := 2*(128*M)*width t*m*(8*N)

theorem trial_degree (f : Interpolator M m H (weight N) (Fin (width t)))
    (p : Fin (8*N) → Fin (width t) → B) (i : Fin (width t)) :
    Word (orderDegree N t M m) (trial f p i) := by
  have v (q : Fin (8*N)) : Word (2*(128*M)*width t*m)
      (fun z => f.eval (ratios z i (p q))) := by
    apply Word.sum (univ : Finset f.S) (fun x z =>
      f.c x * kernel (128*M) m x.val (ratios z i (p q)))
    intro j _
    have h := (kernel_degree j.val i (p q) (128*M) m).scale (f.c j)
    rw [Fintype.card_fin] at h
    exact h
  have h := Word.prod univ (fun q z => f.eval (ratios z i (p q))) (fun q _ => v q)
  rw [card_univ,Fintype.card_fin] at h
  exact h

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
