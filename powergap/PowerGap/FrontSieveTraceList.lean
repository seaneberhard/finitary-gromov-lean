/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

abbrev Table (I : Type) := I → I → ℝ

def pair (A B : Table I) : ℝ := ∑ x, ∑ y, A x y * B x y
def trace (A : Table I) : ℝ := ∑ x, A x x
def aggregate (A : Fin t → Table I) : Table I := fun x y => ∑ i, A i x y

theorem swap_pair (A B : Table I) : pair A B = pair B A := by
  simp [pair, mul_comm]

theorem linear_pair (A : Fin t → Table I) (B : Table I) :
    pair (aggregate A) B = ∑ i, pair (A i) B := by
  unfold pair aggregate
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i : Fin t => fun x => ∑ y, A i x y * B x y)]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem linear_trace (A : Fin t → Table I) :
    trace (aggregate A) = ∑ i, trace (A i) :=
  Finset.sum_comm

theorem trace_lower_aux (A : Table I) (w : ℝ) :
    2*w*trace A - Fintype.card I * w^2 ≤ pair A A := by
  classical
  have aux (x : I) : 2*w*A x x - w^2 ≤ ∑ y, A x y * A x y := by
    refine le_trans ?_ (single_le_sum (s := univ) (f := fun y => A x y * A x y)
      (fun y _ => mul_self_nonneg _) (mem_univ x))
    nlinarith only [sq_nonneg (A x x - w)]
  have h := Finset.sum_le_sum (s := univ) (fun x _ => aux x)
  simpa only [sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul,
    pair, trace] using h

theorem trace_lower (A : Fin t → Table I)
    (hc : 0 ≤ c) (mass : ∀ i, c * Fintype.card I ≤ trace (A i)) :
    (t:ℝ)^2*c^2*Fintype.card I ≤ pair (aggregate A) (aggregate A) := by
  have h : t * (c * Fintype.card I) ≤ trace (aggregate A) := by
    rw [linear_trace]
    simpa using Finset.sum_le_sum (s := univ) (fun i _ => mass i)
  refine le_trans ?_ (trace_lower_aux (aggregate A) (t*c))
  have p := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*((t:ℝ)*c) by positivity)
  linarith only [p]

theorem trace_upper (A : Fin t → Table I) (hb : 0 ≤ b)
    (diag : ∀ i, pair (A i) (A i) ≤ Fintype.card I)
    (off : ∀ i k, i < k → pair (A i) (A k) ≤ b*Fintype.card I) :
    pair (aggregate A) (aggregate A) ≤ ((t:ℝ)+t^2*b)*Fintype.card I := by
  have col (i k : Fin t) :
      pair (A k) (A i) ≤ (if k = i then (Fintype.card I:ℝ) else 0) + b*Fintype.card I := by
    rcases lt_trichotomy k i with z|z|z
    · rw [ite_eq_right (ne_of_lt z), zero_add]
      exact off _ _ z
    · subst k
      rw [ite_eq_left rfl]
      exact (diag _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right (ne_of_gt z), zero_add, swap_pair]
      exact off _ _ z
  have row (i : Fin t) : pair (A i) (aggregate A) ≤
      (Fintype.card I:ℝ)+t*(b*Fintype.card I) := by
    rw [swap_pair, linear_pair]
    simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun k _ => col i k)
  rw [linear_pair]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => row i)) ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem no_long_list [Nonempty I] (A : Fin t → Table I)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (small : 2*b < c^2) (many : 2 < (t:ℝ)*c^2)
    (mass : ∀ i, c * Fintype.card I ≤ trace (A i))
    (diag : ∀ i, pair (A i) (A i) ≤ Fintype.card I)
    (off : ∀ i k, i < k → pair (A i) (A k) ≤ b*Fintype.card I) : False := by
  have upper := trace_upper A hb diag off
  have lower := trace_lower A hc mass
  have dim : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have pos : (0:ℝ) < t := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg c)
    linarith
  have final : (t:ℝ)+t^2*b < t^2*c^2 := by
    have u := mul_lt_mul_of_pos_left small (sq_pos_of_pos pos)
    have v := mul_lt_mul_of_pos_left many pos
    linarith only [u,v]
  exact (not_lt_of_ge (lower.trans upper)) (mul_lt_mul_of_pos_right final dim)

end Growth.Sieve
