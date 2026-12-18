/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RowContraction

/-! Add all the coordinate vectors to each independent list. Averaging their joint energy costs only (1 + 1/m) per slot. -/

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

variable [DecidableEq D]

def paddedRow (u : I → Table M D) (i : I) : M ⊕ D → D → ℝ :=
  Sum.elim (basicRow u i) (fun d x => diag d x)

def padEnergy (u : I → Table M D) (v : (I → D) → E) : ℝ :=
  ∑ z, ‖rowEval v (paddedRow u) z‖^2

theorem padEnergy_nonneg (u : I → Table M D) (v : (I → D) → E) :
    0 ≤ padEnergy u v := sum_nonneg fun _ _ => sq_nonneg _

variable [Nonempty M] [DecidableEq M]

omit [DecidableEq M] [Fintype I] [DecidableEq I] in
theorem padded_inner (u : I → Table M D) (i : I) (x y : D) :
    ∑ z, paddedRow u i z x*paddedRow u i z y =
      Fintype.card M * gram (u i) x y + diag x y := by
  rw [Fintype.sum_sum_type,gram,mul_div_cancel₀ _ (by positivity)]
  simp [paddedRow,basicRow,diag,eq_comm]

theorem padded_mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (x y : I → D) :
    (univ.expect fun u : I → Table M D => rowGram (paddedRow u) x y) =
      (Fintype.card M+1:ℝ) ^ Fintype.card I * diag x y := by
  simp only [rowGram,padded_inner]
  rw [mean_prod (fun i (w : Table M D) =>
    Fintype.card M * gram w (x i) (y i) + diag (x i) (y i))]
  simp only [expect_add_distrib,← mul_expect,mean_gram,Fintype.expect_const,
    ← add_one_mul,prod_mul_distrib,diag_prod,prod_const,card_univ]

theorem padded_total (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (v : (I → D) → E) :
    (univ.expect fun u : I → Table M D => padEnergy u v) =
      (Fintype.card M+1:ℝ) ^ Fintype.card I * ∑ x, ‖v x‖^2 := by
  simp only [padEnergy,row_energy,quad,expect_sum_comm,← expect_mul,padded_mean, mul_assoc]
  simp [diag,ite_mul,mul_sum]

theorem short_power (n : ℕ) {x : ℝ} (p : 0 ≤ x) (s : (n:ℝ)*x ≤ 1/2) :
    (1+x)^n ≤ 1+2*n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at s ⊢
    have r : (n:ℝ)*x ≤ 1/2 := by linarith
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih r) (by positivity : 0 ≤ 1+x)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right r p]

theorem pad_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} (n : ∑ x, ‖v x‖^2 ≤ 1)
    (fit : (Fintype.card I:ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    (univ.expect fun u : I → Table M D => padEnergy u v) ≤
      2*Fintype.card (I → M) := by
  have a : (Fintype.card I:ℝ)*(1 / Fintype.card M) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans fit
  rw [padded_total,Fintype.card_fun,Nat.cast_pow]
  refine (mul_le_of_le_one_right (by positivity) n).trans ?_
  rw [show (Fintype.card M+1:ℝ) = (1+1/Fintype.card M) * Fintype.card M by
    rw [add_mul,one_mul,one_div,inv_mul_cancel₀ (by positivity)],mul_pow]
  exact mul_le_mul_of_nonneg_right ((short_power _ (by positivity) a).trans
    (by linarith only [a])) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
