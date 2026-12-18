/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairAssembly

/-! The sum of the norms of incoherent pieces loses only a square root of their count. This improves the flatness estimate used after a spectral cut. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}
omit [FiniteDimensional ℝ E] in

theorem incoherent_energy {A : Type} [Fintype A] {X : A → E} {r l : ℝ} (p : 0 < r)
    (small : 2*(Fintype.card A:ℝ) ≤ r) (lp : 0 < l) (size : 2*(Fintype.card A:ℝ) ≤ l^2)
    (cross : ∀ i j, i ≠ j → r*|⟪X i,X j⟫| ≤ ‖X i‖*‖X j‖) :
    (∑ i, ‖X i‖) ≤ l*‖∑ i, X i‖ := by
  classical
  have row (i : A) (_ : i ∈ univ) :
      r*‖X i‖^2 ≤ r*⟪X i,∑ j, X j⟫ + ‖X i‖*(∑ j, ‖X j‖) := by
    have entry (j : A) (_ : j ∈ univ) :
        (if j = i then r*‖X i‖^2 else 0) ≤ r*⟪X i,X j⟫ + ‖X i‖*‖X j‖ := by
      split
      next h => subst j; rw [real_inner_self_eq_norm_sq]; exact le_add_of_nonneg_right (by positivity)
      next h => linarith only [cross i j (Ne.symm h),
        mul_le_mul_of_nonneg_left (neg_le_abs ⟪X i,X j⟫) p.le]
    simpa only [sum_ite_eq',ite_eq_left (mem_univ _),sum_add_distrib,← mul_sum,
      ← inner_sum] using sum_le_sum entry
  have total := sum_le_sum row
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_inner,real_inner_self_eq_norm_sq,← sum_mul,
    ← sq] at total
  have cs : (∑ i, ‖X i‖)^2 ≤ (Fintype.card A:ℝ) * ∑ i, ‖X i‖^2 := by
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (fun i => ‖X i‖)
  have bound : (∑ i, ‖X i‖^2) ≤ 2*‖∑ i, X i‖^2 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [total,cs,mul_le_mul_of_nonneg_right small
      (by positivity : 0 ≤ ∑ i, ‖X i‖^2)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [cs,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) (Fintype.card A)),
    mul_le_mul_of_nonneg_right size (sq_nonneg ‖∑ i, X i‖)]

theorem assembly_energy_spread {l : ℝ} (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (lp : 0 < l) (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ l^2) :
    Spread (inserts b c J K) l := by
  rintro H ⟨X,rfl⟩
  let Y : I × UnitIndex J K → E ⊗[ℝ] F := fun a =>
    insertPair b c a.1 (unitTensor J K a.2) (X a)
  have n (a) : ‖Y a‖ = ‖X a‖ := by rw [show Y a = insertPair _ _ _ _ _ from rfl,
    insert_norm,unit_norm,mul_one]
  change √(finrank ℝ E:ℝ)*‖mat (∑ p, Y p)‖ ≤ l*‖∑ p, Y p‖
  rw [map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (incoherent_energy (X := Y) (by positivity) small lp size
    (fun i j h => by rw [n,n]; exact piece_cross b c jk X i j h))
  refine sum_le_sum fun p _ => ?_
  rw [n]
  unfold Y
  apply (mul_le_mul_of_nonneg_left (insert_flat _ _ _ _ _) (by positivity)).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (norm_nonneg _) (unit_flat jk _)

end Sketch
end BGT.Gap.Power.Rotations
