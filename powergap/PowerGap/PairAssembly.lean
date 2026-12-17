/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotTest

/-! Assemble all pair insertions at the distinguished slot. Each input norm is bounded by twice the norm of the sum. -/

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

theorem incoherent {A : Type} [Fintype A] {X : A → E} {r : ℝ} (p : 0 < r)
    (small : 2*(Fintype.card A:ℝ) ≤ r)
    (cross : ∀ i j, i ≠ j → r*|⟪X i,X j⟫| ≤ ‖X i‖*‖X j‖) (k : A) :
    ‖X k‖ ≤ 2*‖∑ j, X j‖ := by
  classical
  obtain ⟨i,_,maxi⟩ := exists_max_image univ (fun i => ‖X i‖) ⟨k,mem_univ _⟩
  refine (maxi k (mem_univ _)).trans ?_
  by_cases z : X i = 0
  · rw [z,norm_zero]; positivity
  have n := norm_pos_iff.mpr z
  have t (j) (_ : j ∈ univ) :
      (if j = i then r*‖X i‖^2 else 0) ≤ r*⟪X i,X j⟫ + ‖X i‖^2 := by
    split
    next e =>
      subst j
      rw [real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖X i‖]
    next e =>
      have h := (cross i j (Ne.symm e)).trans
        (mul_le_mul_of_nonneg_left (maxi j (mem_univ _)) n.le)
      linarith only [h,mul_le_mul_of_nonneg_left (neg_le_abs ⟪X i,X j⟫) p.le]
  have s := sum_le_sum t
  rw [sum_ite_eq',ite_eq_left (mem_univ _),sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum,← inner_sum] at s
  apply le_of_mul_le_mul_left _ (mul_pos p n)
  linarith only [s,mul_le_mul_of_nonneg_right small (sq_nonneg ‖X i‖),
    mul_le_mul_of_nonneg_left (real_inner_le_norm (X i) (∑ j, X j)) p.le]

abbrev Pieces (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] (J K : E →L[ℝ] E) :=
  (p : I × UnitIndex J K) → Tail p.1 D

def assemble (J K : E →L[ℝ] E) : Pieces I D J K →ₗ[ℝ] E ⊗[ℝ] F where
  toFun X := ∑ p, insertPair b c p.1 (unitTensor J K p.2) (X p)
  map_add' := by intro x y; simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' := by intro k x; simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sum]

def inserts (J K : E →L[ℝ] E) := LinearMap.range (assemble b c J K)

variable {X : Pieces I D J K} {r : ℝ} {H : E ⊗[ℝ] F}

theorem piece_cross (jk : ScalarList J K) (X : Pieces I D J K)
    (p q : I × UnitIndex J K) (diff : p ≠ q) :
    √(finrank ℝ E:ℝ)*|⟪insertPair b c p.1 (unitTensor J K p.2) (X p),
      insertPair b c q.1 (unitTensor J K q.2) (X q)⟫| ≤ ‖X p‖ * ‖X q‖ := by
  obtain ⟨j,u⟩ := p
  obtain ⟨k,v⟩ := q
  by_cases eq : k = j
  · subst k
    have h : u ≠ v := fun e => diff (by rw [e])
    simp only [insert_inner,unit_inner,ite_eq_right h,mul_zero,abs_zero]
    positivity
  exact unit_cross b c eq jk _ _ _ _

theorem part_norm (jk : ScalarList J K) (X : Pieces I D J K)
    (pos : 0 < finrank ℝ E) (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (p : I × UnitIndex J K) :
    ‖X p‖ ≤ 2*‖assemble b c J K X‖ := by
  let Y : I × UnitIndex J K → E ⊗[ℝ] F := fun a =>
    insertPair b c a.1 (unitTensor J K a.2) (X a)
  have n (a) : ‖Y a‖ = ‖X a‖ := by rw [show Y a = insertPair _ _ _ _ _ from rfl,
    insert_norm,unit_norm,mul_one]
  rw [← n p]
  exact incoherent (X := Y) (by positivity) small
    (fun i j h => by rw [n,n]; exact piece_cross b c jk X i j h) p

theorem assembly_spread (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ √(finrank ℝ E:ℝ))
    (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ r) : Spread (inserts b c J K) r := by
  rintro H ⟨X,rfl⟩
  let m := √(finrank ℝ E:ℝ)
  change m*‖mat (∑ p, insertPair b c p.1 (unitTensor J K p.2) (X p))‖ ≤ _
  rw [map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold m; positivity)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _ : I × UnitIndex J K, 2*‖assemble b c J K X‖ := by
      refine sum_le_sum fun p _ => ?_
      apply (mul_le_mul_of_nonneg_left (insert_flat _ _ _ _ _) (by unfold m; positivity)).trans
      rw [mul_left_comm]
      exact (mul_le_of_le_one_right (norm_nonneg _) (unit_flat jk _)).trans
        (part_norm b c jk X pos small p)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_comm _ (2:ℝ)]
      exact mul_le_mul_of_nonneg_right size (norm_nonneg _)

end Sketch
end BGT.Gap.Power.Rotations
