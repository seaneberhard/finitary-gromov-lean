/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiberUpdate

/-! Contract the two free slots before applying Cauchy–Schwarz. This avoids the dimension factor from repeating a tail. -/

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

variable {j k : I} {P : Submodule ℝ E} {M N : E ⊗[ℝ] E}

theorem update_twice (j k : I) (f : (I → D) → ℝ) :
    ∑ x, ∑ a, ∑ z, f (Function.update (Function.update x j a) k z) =
      (Fintype.card D:ℝ)^2 * ∑ x, f x := by
  rw [updating_sum j (fun x => ∑ z, f (Function.update x k z)),updating_sum k f,sq,mul_assoc]

theorem fiber_gram (h : k ≠ j) (M N : E ⊗[ℝ] E) (X : Tail j D) (Y : Tail k D) :
    ∑ x, ⟪mat M (tailColumn b j Y x),mat N (tailColumn b k X x)⟫ =
      (Fintype.card D:ℝ)^2 * ⟪insertPair b c j M X,insertPair b c k N Y⟫ := by
  let f := fun x => ⟪mat (insertPair b c j M X) (c x),mat (insertPair b c k N Y) (c x)⟫
  rw [pair_inner c,← update_twice j k f]
  apply sum_congr rfl
  intro x _
  simp only [tailColumn,map_sum,map_smul,sum_inner,inner_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro z _
  have u : tailEntry j X (Function.update (Function.update x j a) k z) =
      tailEntry j X (Function.update x k z) := by
    rw [Function.update_comm h.symm,tail_update]
  unfold f
  rw [insert_entry,insert_entry]
  unfold tailEntry at u
  rw [u, Function.update_of_ne h.symm,Function.update_self,Function.update_self]
  change ⟪_ • _, _ • _⟫ = ⟪_ • _,tailEntry k Y (Function.update (Function.update x j a) k z) • _⟫
  rw [tail_update]
  simp only [real_inner_smul_right,real_inner_smul_left,tailEntry]
  ring

omit [FiniteDimensional ℝ E] in
theorem column_gram_bound {A : Type} [Fintype A] (X Y : A → E)
    (M N : E →L[ℝ] E) (u v : ℝ) (up : 0 ≤ u) (vp : 0 ≤ v)
    (q : ∑ i, ‖X i‖^2 ≤ u^2) (r : ∑ i, ‖Y i‖^2 ≤ v^2) :
    |∑ i, ⟪M (X i),N (Y i)⟫| ≤ u*v*(‖M‖*‖N‖) := by
  have h (i : A) : |⟪M (X i),N (Y i)⟫| ≤ (‖X i‖*‖Y i‖)*(‖M‖*‖N‖) := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (M.le_opNorm _) (N.le_opNorm _)
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul q r (by positivity) (sq_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations
