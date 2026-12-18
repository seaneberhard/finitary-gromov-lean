/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RowSchur

/-! Control the aggregate change of the tests, weighted by their own norms. A Schur estimate uses the energy of the enlarged list. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct
variable {I D M E : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Rot E} {δ ε : ℝ}

theorem weighted_action {A B : Type} [Fintype A] [Fintype B]
    (k : A → B → ℝ) (X : A → E) (Y : B → E) {r : ℝ}
    (row : ∀ i, ∑ j, |k i j| ≤ r) (col : ∀ j, ∑ i, |k i j| ≤ r) :
    ∑ i, ‖∑ j, k i j • Y j‖ * ‖X i‖ ≤ r*((∑ i, ‖X i‖^2) + ∑ j, ‖Y j‖^2) := by
  let a (i : A) (j : B) := |k i j| * ‖X i‖^2
  let b (i : A) (j : B) := |k i j| * ‖Y j‖^2
  calc
    _ ≤ ∑ i, ∑ j, (a i j + b i j) := by
      refine sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg (X i))).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun j _ => ?_
      unfold a b
      rw [norm_smul,Real.norm_eq_abs,mul_assoc,← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      nlinarith only [sq_nonneg (‖Y j‖-‖X i‖),sq_nonneg ‖X i‖,sq_nonneg ‖Y j‖]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := b),mul_add,mul_sum,mul_sum]
      apply add_le_add
      · exact sum_le_sum fun i _ => by
          unfold a
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
      · exact sum_le_sum fun j _ => by
          unfold b
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

variable [DecidableEq D] [DecidableEq M] {h : I → M → D → ℝ}
  {v : (I → D) → E} {u : I → Table M D}

theorem padded_change (step : ∀ i m x, |h i m x| ≤ δ)
    (d : Fintype.card D * δ ≤ ε) (m : Fintype.card M * δ ≤ ε) (p : 0 ≤ ε)
    (fit : Fintype.card I * ε ≤ 1/2)
    (e : padEnergy u v ≤ 4*Fintype.card (I → M)) :
    ∑ y, ‖rowEval v (basicRow u+h) y-rowEval v (basicRow u) y‖ * ‖rowEval v (basicRow u) y‖ ≤
      (16*Fintype.card I*ε)*Fintype.card (I → M) := by
  let k := fun y z => rowCoeff h y z-rowCoeff 0 y z
  have c (y : I → M) : rowEval v (basicRow u+h) y-rowEval v (basicRow u) y =
      ∑ z, k y z • rowEval v (paddedRow u) z := by
    simp only [k,sub_smul,sum_sub_distrib,rowLift_eval,add_zero]
  simp_rw [c]
  refine (weighted_action k _ _ (kernel_row step d p fit) (kernel_column step m p fit)).trans ?_
  have b := (basic_energy u v).trans e
  refine (mul_le_mul_of_nonneg_left (add_le_add b e) (by positivity)).trans_eq ?_
  ring

omit [DecidableEq D] [DecidableEq M] [Fintype M] in
theorem signed_shift [Nonempty D] (b : OrthonormalBasis D ℝ E)
    (U : Rot E) (w : Table M D) (m : M)
    (a : ‖U (probe b w m)-probe b w m‖ ≤ δ) (x : D) :
    |⟪U (signedRow b w m)-signedRow b w m,b x⟫| ≤ Fintype.card D * δ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.norm_eq_one,mul_one]
  rw [probe,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at a
  exact (inv_mul_le_iff₀ (by positivity)).mp a

theorem signed_change [Nonempty D] (b : OrthonormalBasis D ℝ E)
    {κ : ℝ} (fix : ∀ i m, ‖V (probe b (u i) m)-probe b (u i) m‖ ≤ κ)
    (d : Fintype.card D*(Fintype.card D * κ) ≤ ε)
    (m : Fintype.card M*(Fintype.card D * κ) ≤ ε) (p : 0 ≤ ε)
    (fit : Fintype.card I * ε ≤ 1/2)
    (e : padEnergy u v ≤ 4*Fintype.card (I → M)) :
    let Y := rowEval v (basicRow u)
    ∑ y, ‖test b v (fun i => V (signedRow b (u i) (y i))) - Y y‖ * ‖Y y‖ ≤
      (16*Fintype.card I*ε)*Fintype.card (I → M) := by
  have c := padded_change (fun i m => signed_shift b V (u i) m (fix i m)) d m p fit e
  simp only [lifted_test] at c
  exact c

end Sketch
end BGT.Gap.Power.Rotations
