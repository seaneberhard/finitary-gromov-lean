/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdTrace

/-! Summing the two triangles of the Gram matrix of consecutive conjugation operators costs at most twice the diagonal. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

def adCorrelation (V : Rot E) (i j : ℕ) := realTr (op ((V^i)⁻¹*V^j))^2

theorem ad_diag (V : Rot E) (i : ℕ) : adCorrelation V i i = dR E^2 := by
  rw [adCorrelation,inv_mul_cancel,map_one,realTr_one]

theorem ad_flip (V : Rot E) (i j : ℕ) :
    adCorrelation V i j = adCorrelation V j i := ad_pair_symm _ _

omit [FiniteDimensional ℝ E] in
theorem ad_diagonal (V : Rot E) (i j : ℕ) (p : i < j) :
    adCorrelation V i j = realTr (op (V^(j-1-i+1)))^2 := by
  have e : (V^i)⁻¹*V^j = V^(j-1-i+1) := by
    rw [inv_mul_eq_iff_eq_mul,← pow_add,show i+(j-1-i+1)=j by omega]
  rw [adCorrelation,e]

variable [Nontrivial E]

theorem ad_entry (V : Rot E) (J : E →L[ℝ] E) (k : ℕ) :
    realTr (op (V^k))^2 ≤ dR E^2*‖traces J V k‖ := by
  have p : |tau (op (V^k))| ≤ ‖traces J V k‖ := by
    rw [traces,← map_pow op]
    exact Complex.abs_re_le_norm (ctau J (op (V^k)))
  have q : |tau (op (V^k))| ≤ 1 := (tau_bound _).trans (norm_op _)
  have a : tau (op (V^k))^2 ≤ ‖traces J V k‖ := by
    rw [← sq_abs,sq]
    exact (mul_le_of_le_one_left (abs_nonneg _) q).trans p
  have e (U : Rot E) : realTr (op U) = dR E * tau (op U) := by
    rw [tau_eq,mul_inv_cancel_left₀ dR_pos.ne']
  rw [e,mul_pow]
  exact mul_le_mul_of_nonneg_left a (sq_nonneg _)

theorem ShortTail.column (h : ShortTail L J V) (n : ℕ) (l : n ≤ L) :
    ∑ i ∈ range n, adCorrelation V i n ≤ dR E^2*(1/100) := by
  have t := (sum_le_sum_of_subset_of_nonneg (range_mono l)
    (fun _ _ _ => norm_nonneg _)).trans (show ∑ k ∈ range L, ‖traces J V (k+1)‖ ≤ _ from h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (sq_nonneg _))
  rw [mul_sum,← sum_range_reflect (fun k => dR E^2*‖traces J V (k+1)‖) n]
  apply sum_le_sum
  intro i hi
  rw [ad_diagonal _ _ _ (mem_range.mp hi)]
  exact ad_entry _ _ _

theorem ShortTail.pairs (h : ShortTail L J V) (l : n ≤ L) :
    ∑ i ∈ range n, ∑ j ∈ range n, adCorrelation V i j ≤ 2*(n:ℝ)*dR E^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := h.column n (by omega)
    have b : ∑ j ∈ range n, adCorrelation V n j ≤ dR E^2*(1/100) := by
      exact (sum_congr rfl fun j _ => ad_flip V n j).le.trans a
    rw [sum_range_succ,sum_range_succ,ad_diag]
    simp only [sum_range_succ (fun j => adCorrelation V _ j) n,sum_add_distrib,
      Nat.cast_succ]
    linarith only [a,b,ih (by omega),sq_nonneg (dR E)]

end Sketch
end BGT.Gap.Power.Rotations
