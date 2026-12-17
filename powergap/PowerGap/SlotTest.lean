/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotAction

/-! A Parseval estimate against tests that ignore the paired coordinate. It controls both the operator norm and mixed pair overlaps. -/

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
theorem parse_sq {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ E) (x : E) :
    ∑ i, ⟪x,b i⟫^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm (b i),sq]

theorem adjoint_sq {A : Type} [Fintype A] (b : OrthonormalBasis A ℝ F)
    (M : F →L[ℝ] E) (x : E) :
    ∑ i, ⟪M (b i),x⟫^2 = ‖adjoint M x‖^2 := by
  rw [← parse_sq b (adjoint M x)]
  exact sum_congr rfl fun i _ => by rw [adjoint_inner_left,real_inner_comm]

theorem slot_test (j : I) (M : E ⊗[ℝ] E) (X : Tail j D)
    (w : ({i // i ≠ j} → D) → E) {r : ℝ} (n : ∀ y, ‖w y‖ ≤ r) :
    ∑ x, ⟪mat (insertPair b c j M X) (c x),w (splitAt j D x).2⟫^2 ≤
      (‖X‖ * (‖mat M‖*r))^2 := by
  rw [← (splitAt j D).symm.sum_comp,Fintype.sum_prod_type,sum_comm,mul_pow,← parse_sq (tails j D) X,sum_mul]
  refine sum_le_sum fun y _ => ?_
  have e (a : D) : (splitAt j D).symm (a,y) j = a :=
    congrArg Prod.fst ((splitAt j D).apply_symm_apply (a,y))
  simp only [insert_entry,Equiv.apply_symm_apply,e,real_inner_smul_left,mul_pow]
  rw [← mul_sum,adjoint_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ((adjoint (mat M)).le_opNorm _).trans (by
    rw [adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left (n y) (norm_nonneg _))

theorem insert_flat (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) :
    ‖mat (insertPair b c j M X)‖ ≤ ‖X‖ * ‖mat M‖ := by
  rw [← adjoint.norm_map (mat _)]
  apply opNorm_le_bound _ (by positivity)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [← adjoint_sq c,mul_assoc ‖X‖]
  exact slot_test b c j M X (fun _ => x) (fun _ => le_rfl)

theorem tail_duplication (j : I) (X : Tail j D) :
    ∑ x, ⟪X,tails j D (splitAt j D x).2⟫^2 = (Fintype.card D:ℝ)*‖X‖^2 := by
  rw [← (splitAt j D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,parse_sq,sum_const,card_univ,nsmul_eq_mul]

theorem slot_cross {j k : I} (h : k ≠ j) (M N : E ⊗[ℝ] E) (X : Tail j D) (Y : Tail k D) :
    |⟪insertPair b c j M X,insertPair b c k N Y⟫| ≤
      (√(Fintype.card D:ℝ)*‖Y‖) * (‖X‖ * (‖mat M‖ * ‖mat N‖)) := by
  have tst := slot_test b c j M X (fun y => mat N (b (y ⟨k,h⟩))) (r := ‖mat N‖)
    fun _ => ((mat N).le_opNorm _).trans_eq (by rw [b.orthonormal.norm_eq_one,mul_one])
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,pair_inner c,mul_pow,mul_pow (√_),sq_sqrt (by positivity),← tail_duplication k Y]
  simp only [insert_entry b c k,real_inner_smul_right]
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  exact tst

theorem unit_cross {j k : I} (h : k ≠ j) (jk : ScalarList J K)
    (u v : UnitIndex J K) (X : Tail j D) (Y : Tail k D) :
    √(finrank ℝ E:ℝ)*|⟪insertPair b c j (unitTensor J K u) X,
      insertPair b c k (unitTensor J K v) Y⟫| ≤ ‖X‖ * ‖Y‖ := by
  have e := slot_cross b c h (unitTensor J K u) (unitTensor J K v) X Y
  rw [← Module.finrank_eq_card_basis b.toBasis] at e
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  calc
    _ = (‖X‖ * ‖Y‖) * ((√(finrank ℝ E:ℝ)*‖mat (unitTensor J K u)‖)*
        (√(finrank ℝ E:ℝ)*‖mat (unitTensor J K v)‖)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (by positivity) (unit_flat jk _)).trans (unit_flat jk _))

end Sketch
end BGT.Gap.Power.Rotations
