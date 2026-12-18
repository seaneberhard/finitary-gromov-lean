/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningWord

/-! A simultaneous finite sampling lemma with an entropy allowance. All estimates here are counts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {N : ℕ}

theorem moment_bad (s : Finset B) (low : 8*s.card ≤ Fintype.card B) (n : ℕ) :
    8^n * ∑ p : Fin n → B, (2:ℕ)^((univ.filter fun i => p i ∈ s).card) ≤
      (9 * Fintype.card B)^n := by
  let w (b : B) := if b ∈ s then 2 else (1:ℕ)
  have point (p : Fin n → B) :
      2^((univ.filter fun i => p i ∈ s).card) = ∏ i, w (p i) := by
    simp [w,prod_ite]
  have cost : 8 * ∑ b, w b ≤ 9 * Fintype.card B := by
    have e (b : B) : w b = 1 + if b ∈ s then 1 else 0 := by
      by_cases h : b ∈ s <;> simp [w,h]
    simp only [e, sum_add_distrib]
    rw [sum_ite, sum_const_zero, add_zero]
    simpa using (show 8 * (Fintype.card B + s.card) ≤ 9 * Fintype.card B by omega)
  simp_rw [point]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => B) (fun _ x => w x),
    prod_const,card_univ,Fintype.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left cost _

theorem simultaneous [Nonempty B] (s : A → Finset B)
    (low : ∀ a, 8*(s a).card ≤ Fintype.card B) (size : Fintype.card A ≤ 2^N) :
    ∃ p : Fin (8*N) → B, ∀ a,
      (univ.filter fun i => p i ∈ s a).card ≤ 4*N := by
  let w (p : Fin (8*N) → B) (a : A) := 2 ^ (univ.filter fun i => p i ∈ s a).card
  have cost : ∑ p, ∑ a, w p a ≤ ∑ _p : Fin (8*N) → B, (2:ℕ)^(4*N) := by
    apply le_of_mul_le_mul_left _ (show 0 < (8:ℕ)^(8*N) by positivity)
    rw [sum_comm,mul_sum]
    refine (sum_le_sum (fun a _ => moment_bad (s a) (low a) (8*N))).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,sum_const,card_univ,smul_eq_mul,
      Fintype.card_fun,Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ size).trans ?_
    calc
      _ = (2*9^8)^N * Fintype.card B^(8*N) := by
        rw [mul_pow 9,← mul_assoc, pow_mul 9, ← mul_pow]
      _ ≤ (8^8*2^4)^N * Fintype.card B^(8*N) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul]; ac_rfl
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty cost
  refine ⟨p,fun a => le_of_not_gt fun neg => ?_⟩
  have e : w p a ≤ ∑ x, w p x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) neg).not_ge (e.trans hp)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
