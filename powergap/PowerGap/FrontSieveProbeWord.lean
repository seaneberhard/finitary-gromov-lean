/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceList
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn

/-! Noncommutative expansion and exact cancellation of singleton indices. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Sample

variable {A B R : Type} {n k J h : ℕ}

theorem split_sum [Fintype A] [AddCommMonoid B] (f : (Fin (n+1) → A) → B) :
    ∑ w, f w = ∑ x, ∑ v : Fin n → A, f (Fin.cons x v) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

variable [Ring R]

def word (f : Fin n → R) := (List.ofFn f).prod

theorem word_head (f : Fin (n+1) → R) :
    word f = f 0 * word (fun i => f i.succ) := by
  simp only [word,List.ofFn_succ,List.prod_cons]

theorem expand [Fintype A] (v : A → R) (n : ℕ) :
    (∑ i, v i)^n = ∑ w : Fin n → A, word (fun i => v (w i)) := by
  induction n with
  | zero => simp [word]
  | succ m ih =>
    rw [pow_succ',ih,split_sum,Finset.sum_mul]
    exact sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [word_head]
      simp only [Fin.cons_zero,Fin.cons_succ]

theorem cancel [Fintype A] [Nonempty A] (f : A → Fin n → R) (p : Fin n)
    (z : ∑ x, f x p = 0) (same : ∀ i, i ≠ p → ∀ x y, f x i = f y i) :
    ∑ x, word (f x) = 0 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  induction n with
  | zero => exact Fin.elim0 p
  | succ m ih =>
    cases p using Fin.cases with
    | zero =>
      have k (x : A) : (fun i : Fin m => f x i.succ) = (fun i => f a i.succ) :=
        funext fun i => same _ (Fin.succ_ne_zero i) x a
      have e (x : A) : word (f x) = f x 0 * word (fun i : Fin m => f a i.succ) := by
        rw [word_head,k x]
      simp only [e,← Finset.sum_mul,z,zero_mul]
    | succ i =>
      have k (x : A) : f x 0 = f a 0 := same _ (Fin.succ_ne_zero i).symm x a
      have e (x : A) : word (f x) = f a 0 * word (fun j : Fin m => f x j.succ) := by
        rw [word_head,k x]
      have t := ih (fun x j => f x j.succ) i z
        (fun j hj => same j.succ (fun y => hj (Fin.succ_injective _ y)))
      simp only [e,← Finset.mul_sum,t,mul_zero]

end Sample
end Growth.Sieve
