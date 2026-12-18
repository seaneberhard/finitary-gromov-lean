/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LaurentWords

/-! Build the detector by the Laurent word operations, with an explicit degree for the entire tuple product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {m n L : ℕ}

namespace Word

theorem sum {A : Type} (s : Finset A) (f : A → (B → ℂ) → ℂ)
    (h : ∀ i ∈ s, Word n (f i)) : Word n (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {A : Type} (s : Finset A) (f : A → (B → ℂ) → ℂ)
    (h : ∀ i ∈ s, Word n (f i)) : Word (n*s.card) (fun z => ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.mul_succ,Nat.add_comm]
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem single (i : B) (p q : ℕ) : Word (p+q) (fun z : B → ℂ => atom p q (z i)) := by
  let a := fun j : B => if j = i then p else 0
  let b := fun j : B => if j = i then q else 0
  have d : length univ a b = p+q := by simp [length,a,b,sum_add_distrib]
  have e : monomial univ a b = fun z => atom p q (z i) := by
    ext1 z
    rw [monomial,prod_eq_single_of_mem i (mem_univ i)]
    · simp [a,b]
    intro j _ h
    simp [a,b,h,atom]
  rw [← e]
  exact basic a b d.le

theorem idx (i : B) : Word 1 (fun z : B → ℂ => z i) := by
  simpa only [atom,pow_zero,pow_one,mul_one] using single i 1 0

theorem invIdx (i : B) : Word 1 (fun z : B → ℂ => conj (z i)) := by
  simpa only [atom,pow_zero,pow_one,one_mul,Nat.zero_add] using single i 0 1

theorem axis_degree {f : (B → ℂ) → ℂ} (a : Word n f) (L : ℕ) :
    Word (n*L) (fun z => axis L (f z)) := by
  apply scale
  apply sum (range L) (fun i z => (f z)^i)
  intro i hi
  exact (a.pow i).mono (Nat.mul_le_mul_left _ (mem_range.mp hi).le)

end Word

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
