/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceWeak
public import Mathlib.Analysis.Real.Sqrt

/-! A large purity gives one sample direction whose removal pays a definite amount. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

variable {A B : Type} [Fintype A] [Fintype B] {U V : A → Table I}

theorem pair_nonneg (X : Table I) : 0 ≤ pair X X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

theorem pair_cs (X Y : Table I) : pair X Y ^2 ≤ pair X X * pair Y Y := by
  simpa only [Fintype.sum_prod_type, pow_two, pair] using
    (sum_mul_sq_le_sq_mul_sq univ (fun p : I × I => X p.1 p.2) (fun p => Y p.1 p.2))

theorem trace_samples (U : A → Table I) :
    trace (rowGram U) = ∑ a, pair (U a) (U a) := by
  unfold trace rowGram pair
  exact Finset.sum_comm

theorem trace_nonneg (U : A → Table I) : 0 ≤ trace (rowGram U) := by
  rw [trace_samples]
  exact sum_nonneg fun _ _ => pair_nonneg _

theorem purity_dual (U : A → Table I) :
    purity U = ∑ a, ∑ b, pair (U a) (U b)^2 := by
  have h (g : I → I → I → ℝ) :
      (∑ y, ∑ i, ∑ j, g i j y) = ∑ i, ∑ j, ∑ y, g i j y := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  have e : purity U = ∑ x, ∑ i, ∑ j, ∑ y, cov U x i j y ^ 2 :=
    sum_congr rfl fun x _ => h fun i j y => cov U x i j y ^ 2
  rw [e]
  unfold cov pair
  simp only [pow_two, expand_pair]
  simp only [expand_dot]
  rw [cross_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  ring

theorem witnessing_row (U : A → Table I) (high : a * trace (rowGram U) < purity U) :
    ∃ x, a * pair (U x) (U x) < ∑ y, pair (U y) (U x)^2 := by
  rw [trace_samples, purity_dual, Finset.mul_sum, Finset.sum_comm] at high
  by_contra! h
  exact not_le_of_gt high (sum_le_sum fun x _ => h x)

theorem high_direction (U : A → Table I) (ha : 0 ≤ a)
    (high : a * trace (rowGram U) < purity U) :
    ∃ q : A → ℝ, (∑ x, q x ^ 2) = 1 ∧ a < pair (mixture U q) (mixture U q) := by
  obtain ⟨x,hx⟩ := witnessing_row U high
  let v := fun y => pair (U y) (U x)
  let p := ∑ y, v y^2
  have hp : 0 < p := (mul_nonneg ha (pair_nonneg _)).trans_lt hx
  let w := Real.sqrt p
  have wp : 0 < w := Real.sqrt_pos.mpr hp
  have ws : w^2 = p := Real.sq_sqrt hp.le
  let q := fun y => v y / w
  refine ⟨q, ?_, ?_⟩
  · simp only [q, div_pow]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    change p / w^2 = 1
    rw [ws, div_self hp.ne']
  · have h : pair (mixture U q) (U x) = w := by
      change readTable (U x) (mixture U q) = w
      rw [mixture, map_sum]
      have l (y : A) : readTable (U x) (q y • U y) = (v y)^2 / w := by
        rw [map_smul, smul_eq_mul]
        change v y / w * v y = _
        rw [div_mul_eq_mul_div, pow_two]
      simp only [l, div_eq_mul_inv, ← Finset.sum_mul]
      rw [← div_eq_mul_inv]
      change p / w = w
      rw [div_eq_iff wp.ne', ← pow_two, ws]
    have bound := pair_cs (mixture U q) (U x)
    rw [h,ws] at bound
    by_contra! e
    exact not_le_of_gt hx (bound.trans (mul_le_mul_of_nonneg_right e (pair_nonneg _)))

end Growth.Sieve
