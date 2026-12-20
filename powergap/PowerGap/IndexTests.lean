/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SimultaneousSample

/-! A tuple misses a large set or visits an exceptional set with small probability. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {A B : Type} [Fintype A] [Fintype B] {k : ℕ}

def misses (k : ℕ) (s : Finset B) : Finset (Fin k → B) :=
  Fintype.piFinset fun _ => sᶜ

def visit (k : ℕ) (s : Finset B) : Finset (Fin k → B) :=
  univ.biUnion fun j : Fin k => Fintype.piFinset fun i => if i = j then s else univ

theorem misses_size (k : ℕ) (s : Finset B) :
    (misses k s).card = (Fintype.card B - s.card)^k := by
  simp [misses,Fintype.card_piFinset,card_compl]

theorem visit_size (k : ℕ) (s : Finset B) :
    (visit k s).card ≤ k * (s.card * Fintype.card B^(k-1)) := by
  refine card_biUnion_le.trans ?_
  have size (j : Fin k) :
      (Fintype.piFinset (fun i : Fin k => if i = j then s else univ)).card =
        s.card * Fintype.card B^(k-1) := by
    rw [Fintype.card_piFinset]
    have a : (univ.filter fun x => x = j) = ({j} : Finset (Fin k)) := by ext; simp
    have b : (univ.filter fun x => ¬x = j) = ({j} : Finset (Fin k))ᶜ := by ext; simp
    simp only [apply_ite Finset.card,prod_ite,a,b,prod_const,card_compl,card_singleton,
      pow_one,card_univ,Fintype.card_fin]
  simp [size]

theorem visits {s : Finset B} {u : Fin k → B} (i : Fin k) (h : u i ∈ s) :
    u ∈ visit k s := by
  refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro j
  by_cases e : j = i
  · simpa [e] using h
  simp [e]

theorem does_hit {s : Finset B} {u : Fin k → B} (h : u ∉ misses k s) :
    ∃ i, u i ∈ s := by
  by_contra! f
  exact h (Fintype.mem_piFinset.mpr fun i => mem_compl.mpr (f i))

def tests (k : ℕ) (s : Finset B) (a : A → Finset B) :=
  visit k s ∪ univ.biUnion fun i => misses k (a i)

theorem tests_small (s : Finset B) (a : A → Finset B) (pos : 0 < k)
    (tiny : 16 * k * s.card ≤ Fintype.card B)
    (rate : ∀ i, 16 * Fintype.card A * (Fintype.card B - (a i).card)^k ≤ Fintype.card B^k) :
    8 * (tests k s a).card ≤ Fintype.card (Fin k → B) := by
  let bad := fun i => misses k (a i)
  let d := Fintype.card B
  have u : 16 * (visit k s).card ≤ d^k := by
    refine (Nat.mul_le_mul_left 16 (visit_size k s)).trans ?_
    calc
      _ = 16 * k * s.card * d^(k-1) := by dsimp [d]; ac_rfl
      _ ≤ d * d^(k-1) := Nat.mul_le_mul_right _ tiny
      _ = d^k := by rw [← pow_succ', Nat.sub_add_cancel pos]
  have v : 16 * (univ.biUnion bad).card ≤ d^k := by
    by_cases q : Fintype.card A = 0
    · have : IsEmpty A := Fintype.card_eq_zero_iff.mp q
      simp
    apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero q)
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)).trans ?_
    rw [← mul_assoc,mul_comm (Fintype.card A),mul_sum]
    refine (sum_le_sum (fun i _ => (show 16 * Fintype.card A * (bad i).card ≤ d^k by
      rw [show (bad i).card = _ from misses_size k _]
      exact rate i))).trans ?_
    simp
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul_left 8 (card_union_le (visit k s) (univ.biUnion bad))).trans
    (by dsimp [d] at u v; omega)

set_option exponentiation.threshold 25000000

theorem sampling_rate {t n x m : ℕ} (big : 6000001 ≤ t) (large : n ≤ 32*x)
    (cap : m ≤ t^1100462) :
    16*m*(n-x)^(32*t^4) ≤ n^(32*t^4) := by
  have tp : 0 < t := by omega
  have a : 32*(n-x) ≤ 31*n := by omega
  have b : 2*(n-x)^32 ≤ n^32 := by
    apply le_of_mul_le_mul_left _ (show 0 < (31:ℕ)^32 by positivity)
    rw [← mul_assoc, ← mul_pow]
    refine (Nat.mul_le_mul_right _ (by decide : 31^32*2 ≤ (32:ℕ)^32)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left a _
  have c : 16*m ≤ 2^(t^4) := by
    refine (Nat.mul_le_mul (by omega : 16 ≤ t) cap).trans ?_
    rw [← pow_succ']
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_succ' t 3]
    exact Nat.mul_le_mul_left _ ((by omega : 1100462+1 ≤ t).trans (Nat.le_self_pow (by decide) t))
  refine (Nat.mul_le_mul_right _ c).trans ?_
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left b _

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
