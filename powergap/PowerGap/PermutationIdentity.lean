/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LaurentWords

/-! Eliminate one distinct index by swapping its preimage with every unused label. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] [DecidableEq B] {s : Finset B} {a : B}

def symmetricSum (s : Finset B) (p q : B → ℕ) (z : B → ℂ) :=
  ∑ σ : Equiv.Perm B, monomial s p q (z ∘ σ)

theorem swap_sum {b : B} (ha : a ∉ s) (hb : b ∉ s) (p q : B → ℕ) (z : B → ℂ) :
    ∑ σ : Equiv.Perm B, atom (p a) (q a) (z (σ b)) * monomial s p q (z ∘ σ) =
      symmetricSum (insert a s) p q z := by
  let τ : Equiv.Perm B := Equiv.swap a b
  have fix (i : B) (hi : i ∈ s) : τ i = i :=
    Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hi)) (fun e => hb (e ▸ hi))
  rw [symmetricSum,← Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ : Equiv.Perm B => monomial (insert a s) p q (z ∘ σ))]
  apply sum_congr rfl
  intro σ _
  unfold monomial
  rw [prod_insert ha]
  change _ = atom (p a) (q a) (z (σ (τ a))) * _
  rw [show τ a = b from Equiv.swap_apply_left _ _]
  congr 1
  apply prod_congr rfl
  intro i hi
  change _ = atom (p i) (q i) (z (σ (τ i)))
  rw [fix i hi]
  rfl

theorem symmetric_identity (ha : a ∉ s) (p q : B → ℕ) (z : B → ℂ) :
    ((sᶜ).card:ℂ) * symmetricSum (insert a s) p q z =
      (∑ i, atom (p a) (q a) (z i)) * symmetricSum s p q z -
      ∑ b ∈ s, ∑ σ : Equiv.Perm B,
        atom (p a) (q a) (z (σ b)) * monomial s p q (z ∘ σ) := by
  let f (b : B) (σ : Equiv.Perm B) :=
    atom (p a) (q a) (z (σ b)) * monomial s p q (z ∘ σ)
  have e : ∑ b ∈ sᶜ, ∑ σ, f b σ = ((sᶜ).card:ℂ)*symmetricSum (insert a s) p q z := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun _ h => swap_sum ha (mem_compl.mp h) p q z)
  rw [← e,eq_sub_iff_add_eq,add_comm]
  change (∑ b ∈ s, ∑ σ, f b σ) + _ = _
  rw [sum_add_sum_compl,sum_comm,symmetricSum,mul_sum]
  refine sum_congr rfl ?_
  intro σ _
  dsimp only [f]
  rw [← sum_mul,Equiv.sum_comp σ (fun b => atom (p a) (q a) (z b))]

def augment (p : B → ℕ) (a b : B) (i : B) := (if i = b then p a else 0) + p i

omit [Fintype B] in
theorem merge_cost {b : B} (ha : a ∉ s) (hb : b ∈ s) (p q : B → ℕ) :
    length s (augment p a b) (augment q a b) = length (insert a s) p q := by
  unfold length augment
  rw [sum_insert ha]
  simp only [sum_add_distrib,sum_ite_eq',hb,ite_true]
  omega

omit [Fintype B] in
theorem merge_atom {b : B} (hb : b ∈ s) (p q : B → ℕ) (a : B) (z : B → ℂ) :
    monomial s (augment p a b) (augment q a b) z =
      atom (p a) (q a) (z b) * monomial s p q z := by
  unfold monomial augment
  simp only [atom_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem b hb]
  · simp
  intro j _ ne
  simp [ne,atom]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
