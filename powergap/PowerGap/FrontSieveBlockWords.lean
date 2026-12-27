/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveBlockColumns
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! A depth bound entails the stated bound for ordinary word length. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace RealBlocks
open Phases Sample Matrix
open scoped Matrix

variable {G I B : Type} [Group G] [Fintype I] [DecidableEq I]
  {u v : I → ℝ} {s : Finset I} {x y z : G} {a b : ℝ}

open scoped Pointwise
variable [DecidableEq G] {S : Finset G} {n m : ℕ}

theorem word_pair (a : x ∈ S^n) (b : y ∈ S^m) : x*y ∈ S^(n+m) := by
  rw [pow_add]
  exact mul_mem_mul a b

theorem products (one : 1 ∈ S) (inv : ∀ g ∈ S, g⁻¹ ∈ S)
    (b : Born S n x) : x ∈ S^(4^n) ∧ x⁻¹ ∈ S^(4^n) := by
  induction b with
  | @start x hx =>
    rw [pow_zero,pow_one]
    exact ⟨hx,inv x hx⟩
  | @stay n x _ ih =>
    have k : 4^n ≤ 4^(n+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
    exact ⟨pow_subset_pow_right one k ih.1,pow_subset_pow_right one k ih.2⟩
  | @diff n x y _ _ ih jh =>
    have k : 4^n+4^n ≤ 4^(n+1) := by rw [pow_succ]; omega
    rw [mul_inv_rev,inv_inv]
    exact ⟨pow_subset_pow_right one k (word_pair ih.2 jh.1),
      pow_subset_pow_right one k (word_pair jh.2 ih.1)⟩
  | @comm n x y _ _ ih jh =>
    have k : 4^(n+1) = 4^n+4^n+4^n+4^n := by rw [pow_succ]; omega
    rw [k]
    have eq : (bracket x y)⁻¹ = bracket y x := by unfold bracket; group
    rw [eq]
    exact ⟨word_pair (word_pair (word_pair ih.1 jh.1) ih.2) jh.2,
      word_pair (word_pair (word_pair jh.1 ih.1) jh.2) ih.2⟩

theorem words (one : 1 ∈ S) (inv : ∀ g ∈ S, g⁻¹ ∈ S)
    {U : Finset G} (v : Reach S n U) : U ⊆ S^(4^n) :=
  fun _ hx => (products one inv (v _ hx)).1

end RealBlocks
end Growth.Sieve
