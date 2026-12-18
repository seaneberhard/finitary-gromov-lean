/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningWord
public import PowerGap.WeightedWord
public import PowerGap.EdgeMass
public import PowerGap.AdAverage

/-! First and second moments with uniform power cancellation. The diagonal contribution to each normalized moment is exactly the inverse of the length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n v : ℕ}

set_option exponentiation.threshold 1200000

theorem diagonal_sum {a b : ℝ} {f : ℕ → ℕ → ℝ} (bp : 0 ≤ b)
    (diag : ∀ i, f i i = a)
    (other : ∀ i < L, ∀ j < L, i ≠ j → f i j ≤ b) :
    ∑ i ∈ range L, ∑ j ∈ range L, f i j ≤ (L:ℝ)*(a+L*b) := by
  have line (i : ℕ) (hi : i ∈ range L) :
      ∑ j ∈ range L, f i j ≤ a+L*b := by
    refine (sum_le_sum (g := fun j => (if i = j then a else 0)+b) ?_).trans ?_
    · intro j hj
      split_ifs with h
      · subst j; rw [diag]; exact le_add_of_nonneg_right bp
      simpa using other i (mem_range.mp hi) j (mem_range.mp hj) h
    simp [sum_add_distrib,hi]
  exact (sum_le_sum line).trans_eq (by simp [mul_add])

omit [FiniteDimensional ℝ E] in
theorem edge_correlation (V : Rot E) (i j : ℕ) : adCorrelation V i j = edgeWeight V i j^2 := by
  rw [adCorrelation,edgeWeight,sq_abs,map_mul op,map_mul op,realTr_comm]

variable [Nontrivial E]

theorem OpeningWord.edge (w : OpeningWord t v J W) {i j : ℕ}
    (hi : i < j) (hj : j < balancedLength t v) :
    edgeWeight W i j ≤ dR E*openingLimit t := by
  have eq : W^j*(W^i)⁻¹ = W^(j-i) := by
    rw [mul_inv_eq_iff_eq_mul,← pow_add,Nat.sub_add_cancel hi.le]
  have a : |tau (op (W^(j-i)))| ≤ openingLimit t :=
    (Complex.abs_re_le_norm (ctau J (op (W^(j-i))))).trans
      (w.powers _ (by omega) (by omega))
  rw [edgeWeight,eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left a (dR_nonneg E))
  rw [tau_eq,abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E)),
    mul_inv_cancel_left₀ dR_pos.ne']

theorem OpeningWord.off (w : OpeningWord t v J W) :
    ∀ i < balancedLength t v, ∀ j < balancedLength t v, i ≠ j →
      edgeWeight W i j ≤ dR E * openingLimit t := by
  intro i hi j hj ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact w.edge lt hj
  rw [edge_mirror]
  exact w.edge lt hi

theorem OpeningWord.pairs (w : OpeningWord t v J W) :
    ∑ i ∈ range (balancedLength t v), ∑ j ∈ range (balancedLength t v), adCorrelation W i j ≤
    (balancedLength t v:ℝ)*(dR E^2+balancedLength t v*(dR E*openingLimit t)^2) := by
  apply diagonal_sum (sq_nonneg _) (ad_diag W)
  intro i hi j hj ne
  rw [edge_correlation]
  exact pow_le_pow_left₀ (abs_nonneg _) (w.off i hi j hj ne) _

end Sketch
end BGT.Gap.Power.Rotations
