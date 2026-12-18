/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrderDetector

/-! Degree bookkeeping for ordinary and conjugate variables before averaging over permutations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {n m : ℕ}

def atom (p q : ℕ) (z : ℂ) := z^p * conj z^q

def length (s : Finset B) (p q : B → ℕ) := ∑ i ∈ s, (p i + q i)

def monomial (s : Finset B) (p q : B → ℕ) (z : B → ℂ) := ∏ i ∈ s, atom (p i) (q i) (z i)

inductive Word {B : Type} [Fintype B] (n : ℕ) : ((B → ℂ) → ℂ) → Prop
| basic (p q : B → ℕ) (low : length univ p q ≤ n) : Word n (monomial univ p q)
| scale (z : ℂ) {f} (h : Word n f) : Word n (fun x => z * f x)
| add {f g} (a : Word n f) (b : Word n g) : Word n (fun x => f x + g x)

variable {f g : (B → ℂ) → ℂ}

theorem atom_add (p q r s : ℕ) (z : ℂ) :
    atom (p+r) (q+s) z = atom p q z * atom r s z := by
  simp only [atom,pow_add]
  ac_rfl

theorem monomial_mul (p q r s : B → ℕ) (z : B → ℂ) :
    monomial univ (p+r) (q+s) z = monomial univ p q z * monomial univ r s z := by
  simp only [monomial,Pi.add_apply,atom_add,prod_mul_distrib]

theorem length_add (p q r s : B → ℕ) :
    length univ (p+r) (q+s) = length univ p q + length univ r s := by
  rw [length,length,length,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by simp only [Pi.add_apply]; omega)

namespace Word

theorem mono (h : Word n f) (e : n ≤ m) : Word m f := by
  induction h with
  | basic p q u => exact basic p q (u.trans e)
  | scale z _ ih => exact scale z ih
  | add _ _ i j => exact add i j

theorem const (z : ℂ) : Word (B := B) n (fun _ => z) := by
  have p := basic (B := B) (n := n) 0 0 (by simp [length])
  simpa only [monomial,Pi.zero_apply,atom,pow_zero,mul_one,prod_const_one] using scale z p

theorem left (p q : B → ℕ) (lp : length univ p q ≤ m) (h : Word n g) :
    Word (m+n) (fun z => monomial univ p q z * g z) := by
  induction h with
  | basic r s l =>
    have e := basic (n := m+n) (p+r) (q+s)
      (by rw [length_add]; exact Nat.add_le_add lp l)
    simpa only [show monomial univ (p+r) (q+s) =
      (fun z => monomial univ p q z * monomial univ r s z) from funext (monomial_mul p q r s)] using e
  | scale c _ ih =>
    simpa only [mul_left_comm c] using scale c ih
  | add _ _ a b =>
    simpa only [mul_add] using add a b

theorem mul (a : Word m f) (b : Word n g) :
    Word (m+n) (fun z => f z * g z) := by
  induction a with
  | basic p q lp => exact left _ _ lp b
  | scale c _ ih => simpa only [mul_assoc] using scale c ih
  | add _ _ i j => simpa only [add_mul] using add i j

theorem right (h : Word n f) (c : ℂ) : Word n (fun z => f z*c) := by
  simpa only [mul_comm c] using scale c h

theorem pow (h : Word n f) (l : ℕ) : Word (n*l) (fun z => (f z)^l) := by
  induction l with
  | zero => simp only [pow_zero]; exact const _
  | succ l ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul h

end Word

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
