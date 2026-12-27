/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceCross

/-! The cross term costs at most the sum of the two purities. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {A B : Type} [Fintype A] [Fintype B]

theorem purity_swap (U : A → Table I) :
    purity U = ∑ x, ∑ y, ∑ i, ∑ j, (cov U x j i y)^2 := by
  unfold purity
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm

theorem cross_bound (U : A → Table I) (V : B → Table I) :
    2 * cross U V ≤ purity U + purity V := by
  rw [cross_formula, purity_swap V]
  unfold purity
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
    sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (cov U x i j y - cov V x j i y)]

theorem gram_cross (U : A → Table I) (V : B → Table I) :
    pair (rowGram U) (rowGram V) ≤ error U V + 2*cross U V := by
  rw [row_pair]
  unfold error cross
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun i _ =>
    sum_le_sum fun b _ => sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (back (U a) (V b) i j)]

theorem control (U : A → Table I) (V : B → Table I) :
    pair (rowGram U) (rowGram V) ≤ error U V + purity U + purity V := by
  rw [add_assoc]
  exact (gram_cross U V).trans (add_le_add_right (cross_bound U V) _)

theorem incompatible [Nonempty I] (U : Fin t → A → Table I)
    (hc : 0 ≤ c) (hb : 0 ≤ b + 2*a) (small : 2*(b+2*a) < c^2) (many : 2 < (t:ℝ)*c^2)
    (mass : ∀ i, c * Fintype.card I ≤ trace (rowGram (U i)))
    (diag : ∀ i, pair (rowGram (U i)) (rowGram (U i)) ≤ Fintype.card I)
    (light : ∀ i, purity (U i) ≤ a * Fintype.card I)
    (off : ∀ i k, i < k → error (U i) (U k) ≤ b*Fintype.card I) : False := by
  refine no_long_list (fun i => rowGram (U i)) hc hb small many mass diag ?_
  intro i k hik
  refine (control (U i) (U k)).trans ?_
  linarith only [light i, light k, off i k hik]

end Growth.Sieve
