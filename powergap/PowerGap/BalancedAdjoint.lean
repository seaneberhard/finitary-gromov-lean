/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdAverage

/-! A second moment bound for the traces controls the squared Hilbert–Schmidt norm of an average of conjugations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V W : Rot E} {J K : E →L[ℝ] E} {t e v j n k m L : ℕ}
variable [Nontrivial E]

set_option exponentiation.threshold 1200000

theorem ad_column (h : ∑ j ∈ range L, tau (op (V^(j+1)))^2 ≤ (t:ℝ)^5004)
    (le : n ≤ L) : ∑ i ∈ range n, adCorrelation V i n ≤ dR E^2*(t:ℝ)^5004 := by
  have c := (sum_le_sum_of_subset_of_nonneg (range_mono le)
    (fun _ _ _ => sq_nonneg _)).trans h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c (sq_nonneg _))
  rw [mul_sum,← sum_range_reflect (fun j => dR E^2*tau (op (V^(j+1)))^2) n]
  apply sum_le_sum
  intro i hi
  rw [ad_diagonal _ _ _ (mem_range.mp hi),← mul_pow,tau_eq,mul_inv_cancel_left₀ dR_pos.ne']

theorem ad_pairs (h : ∑ j ∈ range L, tau (op (V^(j+1)))^2 ≤ (t:ℝ)^5004)
    (le : n ≤ L) : ∑ i ∈ range n, ∑ j ∈ range n, adCorrelation V i j ≤
      (n:ℝ)*dR E^2*(1+2*(t:ℝ)^5004) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ad_column h (by omega : n ≤ L)
    have b : ∑ j ∈ range n, adCorrelation V n j ≤ dR E^2*(t:ℝ)^5004 :=
      (sum_congr rfl fun j _ => ad_flip V n j).le.trans a
    rw [sum_range_succ,sum_range_succ,ad_diag]
    simp only [sum_range_succ (fun j => adCorrelation V _ j) n,sum_add_distrib,Nat.cast_succ]
    linarith only [a,b,ih (by omega)]

theorem ad_mass (big : 600001 ≤ t) (vp : 5005 ≤ 2*v)
    (h : ∑ j ∈ range (t^(2*v)), tau (op (V^(j+1)))^2 ≤ (t:ℝ)^5004) :
    realTr (adjoint (adAverage V (t^(2*v)))*adAverage V (t^(2*v))) ≤
      2*dR E^2 / (t:ℝ)^(2*v-5005) := by
  have tp : (3:ℝ) ≤ t := by exact_mod_cast (by omega : 3 ≤ t)
  have one : (1:ℝ) ≤ (t:ℝ)^5004 := one_le_pow₀ (by linarith)
  have b : 1+2*(t:ℝ)^5004 ≤ (t:ℝ)^5005 := by
    rw [pow_succ' _ 5004]
    linarith only [one,mul_le_mul_of_nonneg_right tp (by positivity : (0:ℝ) ≤ (t:ℝ)^5004)]
  rw [adAverage_square]
  have hp := ad_pairs h le_rfl
  refine (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left b
    (by positivity))) (sq_nonneg _)).trans ?_
  rw [Nat.cast_pow]
  have w : (t:ℝ)^(2*v) = (t:ℝ)^(2*v-5005)*(t:ℝ)^5005 := by
    rw [← pow_add,Nat.sub_add_cancel vp]
  rw [w]
  field_simp
  nlinarith only [sq_nonneg (dR E)]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
