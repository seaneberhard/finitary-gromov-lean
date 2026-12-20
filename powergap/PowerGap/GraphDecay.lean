/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GraphSpectrum

/-! A low first trace and a second trace close to one imply a small exterior inner product. -/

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

set_option exponentiation.threshold 25000000
variable {t n d : ℕ}

variable {ι : Type} [Fintype ι] {a : ι → ℝ} {s : ℝ}

theorem graph_small_slots (v : ∀ i, 0 ≤ a i) (w : ∀ i, a i ≤ 1) (p : 0 < s)
    (m : ∑ i, a i ≤ (Fintype.card ι:ℝ)*(3/5))
    (k : (∑ i, a i*(1-a i)) ≤ (Fintype.card ι:ℝ)*s/8) :
    Fintype.card ι ≤ 4*(univ.filter (fun i => a i ≤ s)).card := by
  classical
  have bound : ∑ i, s*(1-a i) ≤ ∑ i, ((if a i ≤ s then s else 0)+a i*(1-a i)) := by
    apply sum_le_sum
    intro i _
    split_ifs with h
    · have k₀ := mul_nonneg (v i) (sub_nonneg.mpr (w i))
      have k₁ := mul_nonneg p.le (v i)
      linarith only [k₀,k₁]
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (sub_nonneg.mpr (w i))
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at bound
  have b := mul_le_mul_of_nonneg_left m p.le
  have u := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) p.le
  have t₀ : (Fintype.card ι:ℝ) ≤ 4*((univ.filter fun i => a i ≤ s).card:ℝ) := by
    apply le_of_mul_le_mul_left _ p
    linarith only [b,u,k,bound]
  exact_mod_cast t₀

theorem graph_product (v : ∀ i, 0 ≤ a i) (w : ∀ i, a i ≤ 1)
    (p : 0 < s) (hs : s ≤ 1)
    (c : Fintype.card ι ≤ 4*(univ.filter (fun i => a i ≤ s^4)).card) :
    ∏ i, a i ≤ s^Fintype.card ι := by
  classical
  refine le_trans (b := ∏ i, if a i ≤ s^4 then s^4 else 1) ?_ ?_
  · refine prod_le_prod₀ (fun i _ => v i) (fun i _ => ?_)
    split_ifs with h
    · exact h
    · exact w i
  rw [← prod_filter,prod_const,← pow_mul]
  exact pow_le_pow_of_le_one p.le hs c

variable [Nontrivial E]

theorem graph_decay (p : 0 < s) (hs : s ≤ 1)
    (m : tau (op U) ≤ 1/5) (k : 1 - tau (op (U*U)) ≤ s^4) :
    LinearMap.det (halfSum U).toLinearMap ^ 2 ≤ s^finrank ℝ E := by
  obtain ⟨b,a,h,v⟩ := gram_diagonal (Y := halfSum U)
  have w (i) : a i ≤ 1 := (gram_length h i).symm.trans_le
    (midpoint_contract U _ (b.orthonormal.norm_eq_one _))
  rw [← graph_gram_det,graph_diagonal_det h]
  refine (graph_product v w p hs ?_).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨c,f⟩ := graph_diagonal_traces h
  obtain ⟨g,r⟩ := midpoint_traces U
  rw [tau_eq,midpointSquare,c,← div_eq_inv_mul,div_eq_iff dR_pos.ne'] at g
  rw [tau_eq,midpointSquare,f,← div_eq_inv_mul,div_eq_iff dR_pos.ne'] at r
  apply graph_small_slots v w (by positivity)
  · rw [Fintype.card_fin,g]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (by linarith) (dR_nonneg E))
  rw [Fintype.card_fin,r]
  change _ ≤ dR E * s^4/8
  linarith only [mul_le_mul_of_nonneg_right k (dR_nonneg E)]

end Sketch
end BGT.Gap.Power.Rotations
